import Metalanguage.SubjectReduction

/- # The mixed atom (case48's concrete-vs-class pairing) is FALSE
   as stated: the completion-element list counterexample.

   The kForStart's per-atom dispatch pairs a CONCRETE list atom of
   the refined world with the ANY-LIST CLASS atom of the coarse
   world whenever the refined's popped slot carries the concrete
   list and the coarse's carries the class (atomCov only requires
   the LIST's tag to match — the ELEMENTS are unconstrained). The
   concrete simulation then binds the loop variable to the
   ELEMENT's atom — here a normal completion — which is covered by
   NEITHER of the while-trick's falls: the tail's fall (the
   variable UNBOUND there) nor the iteration's exit fall (the
   variable at the join's notPresent :: anyT binding — the
   completion atom complN is below nothing in that lattice).

   Consequence: the mixed-atom case needs a statement-level fix —
   the refined world's σ-slot list-atoms must carry only
   anyT-coverable elements (the "list cleanliness" invariant —
   exactly what the kEval const-list push already guarantees on
   the reachable paths: typeOfE's list-const row demands
   `vs.all (tmoves [typeOfV v] anyT)`), or the dispatch must send
   the concrete atom to the while-trick as well. -/

private def cexη : HeapCallableTy := fun _ => Bool.false

/-- The coarse world: the any-list CLASS atom in the popped slot. -/
def cexCoarse : World := { η := cexη, Γ := [], σ := [[.anyValue .list]] }

/-- The refined world: the CONCRETE list (carrying a normal
    completion element) in the popped slot. -/
def cexRefined : World :=
  { η := cexη, Γ := [],
    σ := [[.isValue (.listV [.compl Bool.false .undefined])]] }

def cexFor : List Instr := [.kForStart "x" []]

/-- The refined's concrete simulation's leaf: the loop variable
    bound to the completion element's atom. -/
def cexLeaf : World :=
  { η := cexη, Γ := [("x", [VTy.complN (VTy.isValue JSValue.undefined)])], σ := [] }

/-- The refined's kForStart result: the concrete simulation over
    the singleton completion-element list — one fall, the leaf. -/
theorem cexLHS : checkSeq [] [] cexRefined cexFor
    = TCResult.flows
        { exits := Bool.false, throws := Bool.false, falls := [cexLeaf],
          assumes := [] } := by
  unfold cexRefined cexFor cexLeaf checkSeq
  have hpop : popA (VTy.anyValue Ctor.list)
      [[VTy.isValue (JSValue.listV [JSValue.compl Bool.false JSValue.undefined])]]
      = some [] := rfl
  rw [hpop]
  show mergeTC vacOk
      (checkForList [] [] { η := cexη, Γ := [], σ := [] } "x" [] []
        [JSValue.compl Bool.false JSValue.undefined])
    = TCResult.flows
        { exits := Bool.false, throws := Bool.false, falls := [cexLeaf],
          assumes := [] }
  unfold checkForList
  unfold checkSeq
  have htoe : typeOfE [] ({ η := cexη, Γ := [], σ := [] } : World).Γ
      (Expr.const (JSValue.compl Bool.false JSValue.undefined))
      = some [VTy.complN (VTy.isValue JSValue.undefined)] := by
    simp [typeOfE, typeOfV]
  rw [htoe]
  dsimp only
  have hnorm : normalizeTy cexη [VTy.complN (VTy.isValue JSValue.undefined)]
      = [VTy.complN (VTy.isValue JSValue.undefined)] := rfl
  rw [hnorm]
  unfold checkSeq
  rw [show step1 [] (Instr.kSet "x")
        { η := cexη, Γ := [], σ := [[VTy.complN (VTy.isValue JSValue.undefined)]] }
      = some [{ η := cexη, Γ := [("x", [VTy.complN (VTy.isValue JSValue.undefined)])],
                σ := [] }] from rfl]
  dsimp only
  unfold forkTC
  dsimp only
  unfold checkSeq
  simp only [List.foldl, mergeTC, markThrow, noFlows, vacOk]
  unfold checkForList
  unfold checkSeq
  simp only [List.nil_append, List.foldl]
  rfl

/-- The refined world IS below the coarse (the atomCov: the list's
    tag matches the class; the completion element rides inside the
    value where the coverage cannot see it). -/
private theorem cexWL : worldLe cexRefined cexCoarse := by
  refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x t' ht'
    exact absurd ht' (by simp [tyLookup, cexRefined])
  · intro x t ht hne
    exact absurd ht (by simp [tyLookup, cexCoarse])
  · refine ⟨⟨rfl, ?_⟩, True.intro⟩
    intro _ heq
    exact absurd heq (by simp)
  · intro x t' ht'
    exact absurd ht' (by simp [tyLookup, cexRefined])
  · refine ⟨?_, True.intro⟩
    intro a' ha'
    rcases List.mem_singleton.mp ha' with rfl
    refine ⟨VTy.anyValue Ctor.list, by simp, ⟨rfl, ?_, True.intro⟩⟩
    intro f dec hdec
    unfold predDecide at hdec
    split at hdec
    · injection hdec with h2
      rw [← h2]
    · injection hdec with h2
      rw [← h2]
    · injection hdec with h2
      rw [← h2]
      rfl
    · exact absurd hdec (by simp)

/-- THE MIXED-ATOM CASE IS FALSE: the refined's concrete simulation
    (with the completion element) has a fall the while-trick's
    verdict cannot cover. -/
theorem mixed_atom_case_false :
    ¬ (∀ w' : World, worldLe w' cexCoarse →
        specLe (checkSeq [] [] w' cexFor) (checkSeq [] [] cexCoarse cexFor)) := by
  intro h
  have hw := h cexRefined cexWL
  rw [cexLHS] at hw
  have hR : ∃ fb : Flows, checkSeq [] [] cexCoarse cexFor = TCResult.flows fb := by
    cases hc : checkSeq [] [] cexCoarse cexFor with
    | flows fb => exact ⟨fb, rfl⟩
    | reject s why =>
        exfalso
        have hn : (match checkSeq [] [] cexCoarse cexFor with
          | TCResult.flows _ => Bool.true
          | TCResult.reject _ _ => Bool.false) = Bool.true := by native_decide
        rw [hc] at hn
        exact Bool.noConfusion hn
  obtain ⟨fb, hR⟩ := hR
  rw [hR] at hw
  have hleaf := hw cexLeaf (by simp)
  obtain ⟨u, hu, hle⟩ := hleaf
  obtain ⟨hη, hΓ, hσ, hcov, hσc⟩ := hle
  have hlk : tyLookup cexLeaf.Γ "x"
      = some [VTy.complN (VTy.isValue JSValue.undefined)] := rfl
  have hnocompl : (match checkSeq [] [] cexCoarse cexFor with
      | .flows fb2 => fb2.falls.all (fun (u2 : World) =>
          match tyLookup u2.Γ "x" with
          | some t => t.all (fun (a : VTy) =>
              match a with | .complN _ => false | _ => true)
          | none => true)
      | .reject _ _ => true) = true := by native_decide
  rw [hR] at hnocompl
  simp only at hnocompl
  have hu2 : ∀ (z : World), z ∈ fb.falls →
      (match tyLookup z.Γ "x" with
       | some t => t.all (fun (a : VTy) =>
           match a with | .complN _ => false | _ => true)
       | none => true) = true :=
    List.all_eq_true.mp hnocompl
  cases hul : tyLookup u.Γ "x" with
  | none =>
      have hiso := hΓ.1 "x"
      rw [hlk, hul] at hiso
      exact Bool.noConfusion hiso
  | some t =>
      have hfreeB : ∀ (b : VTy), b ∈ t →
          (match b with | .complN _ => false | _ => true) = true := by
        have h3 : t.all (fun (a : VTy) =>
            match a with | .complN _ => false | _ => true) = true := by
          have hut := hu2 u hu
          rw [hul] at hut
          exact hut
        exact List.all_eq_true.mp h3
      have hcover := hΓ.2.1 "x" [VTy.complN (VTy.isValue JSValue.undefined)] hlk
      obtain ⟨t2, ht2, hty⟩ := hcover
      rw [hul] at ht2
      have ht2t : t2 = t := (Option.mem_some_iff.mp ht2).symm
      subst ht2t
      have hany : ∃ (b : VTy), b ∈ t2 ∧
          tmovesV (VTy.complN (VTy.isValue JSValue.undefined)) b = true := by
        have htt : tmoves [VTy.complN (VTy.isValue JSValue.undefined)] t2 = true := hty
        unfold tmoves at htt
        have htt2 : (List.any t2
            (fun (b : VTy) => tmovesV (VTy.complN (VTy.isValue JSValue.undefined)) b)) = true := by
          have h4 : ∀ (c : VTy), c ∈ [VTy.complN (VTy.isValue JSValue.undefined)] →
              (List.any t2 (fun (b : VTy) => tmovesV c b)) = true :=
            List.all_eq_true.mp htt
          exact h4 (VTy.complN (VTy.isValue JSValue.undefined)) (List.mem_singleton_self _)
        exact List.any_eq_true.mp htt2
      obtain ⟨b, hb, hbe⟩ := hany
      have hbfree := hfreeB b hb
      have hbnc : ∀ (q : VTy), b ≠ VTy.complN q := by
        intro q heq
        rw [heq] at hbfree
        have hf : (match VTy.complN q with | .complN _ => false | _ => true) = true := hbfree
        exact Bool.noConfusion hf
      have hb2 : tmovesV (VTy.complN (VTy.isValue JSValue.undefined)) b = false := by
        cases b with
        | complN q => exact absurd rfl (hbnc q)
        | isValue v2 => rfl
        | anyValue c2 => rfl
        | desc fs2 => rfl
        | complT => rfl
        | notPresent => rfl
      rw [hb2] at hbe
      exact Bool.noConfusion hbe