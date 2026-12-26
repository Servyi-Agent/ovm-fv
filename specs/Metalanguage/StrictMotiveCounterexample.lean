import Metalanguage.SubjectReduction

/- # The strict-specLe loop motive is FALSE: the machine-checked
   counterexample.

   The `checkSeq_specialize` fuel cases (58/60) cannot demand the
   STRICT `specLe` for `checkLoopIter` at a universal fuel: at
   fuel 1 the refined world's round-1 join is legitimately unstable
   (its smaller binding lacks the written atom, so the join ADDS
   it — one more round is genuinely needed), sending the recursion
   to fuel 0, which rejects with "loop invariant did not
   stabilize" — while the coarse world's round-1 join is already
   stable (its binding contains the atom) and EXITS with flows.
   `specLe (reject) (flows)` is False by definition.

   THE EXACT INSTANCE: the worlds differ ONLY in x's binding —
   the coarse carries the GENERALIZED atom (`.anyValue .bool`,
   what the join's gen part produces from the boolean write); the
   refined carries only `notPresent`. The body is the two-instr
   write `kEval (const (boolean true)); kSet "x"`; the writes are
   `["x"]`; the fuel is 1.

   (Reproduction note: the coarse's binding must carry the
   GENERALIZED atom — with the raw `.isValue (.boolean true)`
   instead, BOTH sides are unstable — generalization lifts
   isValue atoms to their classes — and both reject, giving no
   counterexample.)

   Consequence: the loop-level motive must be the RELAXED
   `specLeR` (the reject escape: a reject is a correct
   more-precise verdict); the checkSeq level stays strict because
   the kForStart merge absorbs the escape (a rejecting iteration
   contributes no falls; the tail part carries the cover). -/

private def cexη : HeapCallableTy := fun _ => Bool.false

/-- The coarse world: x's binding carries notPresent + the class atom. -/
def cexCoarse : World :=
  { η := cexη, Γ := [("x", [VTy.notPresent, .anyValue .bool])], σ := [] }

/-- The refined world: x's binding carries only notPresent. -/
def cexRefined : World :=
  { η := cexη, Γ := [("x", [VTy.notPresent])], σ := [] }

/-- The body: write the boolean's atom into x. -/
def cexBody : List Instr :=
  [.kEval (.const (.boolean Bool.true)), .kSet "x"]

/-- The refined at fuel 1 REJECTS: round 1's join is unstable, the
    fuel-0 recursion rejects. -/
example : (match checkLoopIter [] [] cexRefined ["x"] cexBody [] .kRet 1 with
           | TCResult.reject _ why => why
           | TCResult.flows _ => "?")
    = "loop invariant did not stabilize" := by
  native_decide

/-- The coarse at fuel 1 FLOWS: round 1's join reproduces the input
    (stable), the tail exits. -/
example : (match checkLoopIter [] [] cexCoarse ["x"] cexBody [] .kRet 1 with
           | TCResult.flows _ => Bool.true
           | TCResult.reject _ _ => Bool.false) = Bool.true := by
  native_decide

private theorem cexTyLe : tyLe [VTy.notPresent] [VTy.notPresent, .anyValue .bool] := by
  unfold tyLe tmoves
  simp [tmovesV]

private theorem cexWL : worldLe cexRefined cexCoarse := by
  have hlk' : tyLookup cexRefined.Γ "x" = some [VTy.notPresent] := rfl
  have hlk : tyLookup cexCoarse.Γ "x" = some [VTy.notPresent, .anyValue .bool] := rfl
  have hnil : ∀ y : «String», y ≠ "x" →
      tyLookup cexRefined.Γ y = none ∧ tyLookup cexCoarse.Γ y = none := by
    intro y hy
    constructor
    · exact if_neg (fun hc => hy ((eq_of_beq hc).symm))
    · exact if_neg (fun hc => hy ((eq_of_beq hc).symm))
  refine ⟨rfl, ⟨?_, ?_, ?_⟩, True.intro, ?_, True.intro⟩
  · intro x
    by_cases hx : x = "x"
    · subst hx; rw [hlk', hlk]; rfl
    · obtain ⟨h1, h2⟩ := hnil x hx; rw [h1, h2]
  · intro x t' ht'
    by_cases hx : x = "x"
    · subst hx
      have hc : some [VTy.notPresent] = some t' := ht'
      injection hc with hc2
      subst hc2
      exact ⟨[VTy.notPresent, .anyValue .bool], hlk, cexTyLe⟩
    · obtain ⟨h1, _⟩ := hnil x hx
      rw [h1] at ht'
      exact absurd ht' (by simp)
  · intro x t ht hne
    by_cases hx : x = "x"
    · subst hx
      have hc : some [VTy.notPresent, .anyValue .bool] = some t := ht
      injection hc with hc2
      subst hc2
      exact ⟨[VTy.notPresent], hlk', by simp, cexTyLe⟩
    · obtain ⟨_, h2⟩ := hnil x hx
      rw [h2] at ht
      exact absurd ht (by simp)
  · intro x t' ht'
    by_cases hx : x = "x"
    · subst hx
      have hc : some [VTy.notPresent] = some t' := ht'
      injection hc with hc2
      subst hc2
      refine ⟨[VTy.notPresent, .anyValue .bool], hlk, ?_⟩
      intro a ha
      have ha' : a = VTy.notPresent := by
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · exact absurd h (by simp)
      subst ha'
      exact ⟨VTy.notPresent, by simp, atomCov_refl _ _⟩
    · obtain ⟨h1, _⟩ := hnil x hx
      rw [h1] at ht'
      exact absurd ht' (by simp)

/-- THE STRICT MOTIVE IS FALSE at fuel 1: the refined rejects, the
    coarse flows, and `specLe (reject) (flows)` is False. -/
theorem strict_loop_motive_false :
    ¬ (∀ w' w : World, worldLe w' w →
        specLe (checkLoopIter [] [] w' ["x"] cexBody [] .kRet 1)
               (checkLoopIter [] [] w  ["x"] cexBody [] .kRet 1)) := by
  intro h
  have hw := h cexRefined cexCoarse cexWL
  have hrej : (match checkLoopIter [] [] cexRefined ["x"] cexBody [] .kRet 1 with
           | TCResult.reject _ _ => Bool.true
           | TCResult.flows _ => Bool.false) = Bool.true := by native_decide
  have hflows : (match checkLoopIter [] [] cexCoarse ["x"] cexBody [] .kRet 1 with
           | TCResult.flows _ => Bool.true
           | TCResult.reject _ _ => Bool.false) = Bool.true := by native_decide
  have hL : ∃ s why, checkLoopIter [] [] cexRefined ["x"] cexBody [] .kRet 1
      = TCResult.reject s why := by
    cases hc : checkLoopIter [] [] cexRefined ["x"] cexBody [] .kRet 1 with
    | reject s why => exact ⟨s, why, rfl⟩
    | flows fb =>
        rw [hc] at hrej
        simp at hrej
  obtain ⟨s, why, hL⟩ := hL
  rw [hL] at hw
  have hR : ∃ fb, checkLoopIter [] [] cexCoarse ["x"] cexBody [] .kRet 1
      = TCResult.flows fb := by
    cases hc : checkLoopIter [] [] cexCoarse ["x"] cexBody [] .kRet 1 with
    | flows fb => exact ⟨fb, rfl⟩
    | reject s why =>
        rw [hc] at hflows
        simp at hflows
  obtain ⟨fb, hR⟩ := hR
  rw [hR] at hw
  exact hw
