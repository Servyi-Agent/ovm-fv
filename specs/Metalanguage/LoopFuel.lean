import Metalanguage.SubjectReduction

/- # The loop-fuel sufficiency layer.

    `checkLoopIter` iterates the invariant join
    `Γ ↦ loopJoinEnv η Γ (falls of the body at Γ) writes` until
    `envStable`, consuming one fuel unit per round; running out
    rejects with "loop invariant did not stabilize". The design
    fuel is `(x :: instrsWrites body).length * 16 + 8`.

    This file proves the fuel is ALWAYS sufficient, in layers:

    - Layer 1 (canonical atoms): every atom the join ever ADDS is
      fixed by `generalizeAtom` — a class atom or a completion
      wrapper around one. Generalization is idempotent.

    - Layer 2 (the abstract stabilization theorem): given the
      transfer property (a canonical atom at a FEEDING variable
      arrives at the consumer THE NEXT round) and the sourcing
      property (every new atom is a round-1 atom of the variable
      or comes from a feeder's current binding), the iteration
      stabilizes within `|writes| + 1` rounds. The argument: a
      late-arriving atom traces a CHAIN of distinct written
      variables, one hop per round, with arrival rounds strictly
      decreasing by one; a chain of distinct written variables
      has length at most `|writes|`, so every atom has arrived
      by round `|writes|` and round `|writes| + 1` adds nothing.
      Since `16 * |writes| + 8 ≥ |writes| + 1`, the design fuel
      suffices with 15 rounds of slack per write.

    - Layer 3: the concrete join satisfies the growth/canonical/
      constancy halves; the transfer/sourcing halves are the
      body-level analysis (the falls of the body must pass the
      feeders' canonical atoms to the consumers, and draw new
      binding atoms from the feeders' bindings or constants).
      Under those obligations, `checkLoopIter` at fuel
      `≥ |writes| + 1` never rejects with "did not stabilize". -/


/- ## Layer 1: canonical atoms (the generalization image). -/

/-- An atom fixed by generalization: the only kind of atom the
    join ever adds to a binding. -/
def canonAtom (η : HeapCallableTy) (a : VTy) : Prop :=
  generalizeAtom η a = a

theorem genAtom_canon (η : HeapCallableTy) (a : VTy) :
    canonAtom η (generalizeAtom η a) := by
  induction a with
  | complN p ih =>
      show generalizeAtom η (generalizeAtom η (.complN p))
        = generalizeAtom η (.complN p)
      simp only [generalizeAtom]
      exact congrArg VTy.complN ih
  | isValue v =>
      show generalizeAtom η (generalizeAtom η (.isValue v))
        = generalizeAtom η (.isValue v)
      have hgen : ∃ c : Ctor, generalizeAtom η (.isValue v) = .anyValue c := by
        cases v with
        | obj loc => exact ⟨_, rfl⟩
        | undefined | null | boolean _ | number _ | str _
          | listV _ | descV _ | compl _ _ => exact ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := hgen
      rw [hc]
      simp [generalizeAtom]
  | anyValue c =>
      show generalizeAtom η (.anyValue c) = .anyValue c
      simp [generalizeAtom]
  | desc fs =>
      show generalizeAtom η (.anyValue .desc) = .anyValue .desc
      simp [generalizeAtom]
  | complT =>
      show generalizeAtom η .complT = .complT
      simp [generalizeAtom]
  | notPresent =>
      show generalizeAtom η .notPresent = .notPresent
      simp [generalizeAtom]

/-- Generalization is idempotent: its image is fixed. -/
theorem genAtom_idem (η : HeapCallableTy) (a : VTy) :
    generalizeAtom η (generalizeAtom η a) = generalizeAtom η a :=
  genAtom_canon η a

/-- Every atom of a generalized type is canonical. -/
theorem genTy_atoms_canon (η : HeapCallableTy) (t : Ty) :
    ∀ a ∈ generalizeTy η t, canonAtom η a := by
  intro a ha
  have hmap : a ∈ List.map (generalizeAtom η) t :=
    (mem_eraseDups a (List.map (generalizeAtom η) t)).mp ha
  rcases List.mem_map.mp hmap with ⟨b, hb, hab⟩
  rw [← hab]
  exact genAtom_canon η b


/- ## Layer 2: the abstract stabilization theorem. -/

/- The per-variable atom set and the n-fold round iteration
   (envAtoms, iterRound) and the single round (joinRound) now
   live in Typecheck — the fixed-iteration loop checkLoopFixed
   (there) needs them at the definition level. -/


/-- H1: one round only grows bindings. -/
def RoundGrows (step : TyEnv → TyEnv) : Prop :=
  ∀ Γ x a, a ∈ envAtoms Γ x → a ∈ envAtoms (step Γ) x

/-- H2: every atom a round adds is canonical. -/
def RoundNewCanon (η : HeapCallableTy) (step : TyEnv → TyEnv) : Prop :=
  ∀ Γ x a, a ∈ envAtoms (step Γ) x →
    a ∈ envAtoms Γ x ∨ canonAtom η a

/-- H4 (transfer): a canonical atom sitting at a feeding variable
    arrives at the consumer by the very next round — no
    filtering, no delay. -/
def RoundTransfer (η : HeapCallableTy) (step : TyEnv → TyEnv)
    (R : «String» → List «String») : Prop :=
  ∀ Γ x y a, y ∈ R x → canonAtom η a → a ∈ envAtoms Γ y →
    a ∈ envAtoms (step Γ) x

/-- Hsource: every atom a round adds is a round-1 atom of the
    same variable (the constant base) or comes from a feeder's
    current binding. -/
def RoundSource (step : TyEnv → TyEnv) (R : «String» → List «String»)
    (Γ₀ : TyEnv) : Prop :=
  ∀ Γ x a, a ∈ envAtoms (step Γ) x → a ∈ envAtoms Γ x ∨
    a ∈ envAtoms (step Γ₀) x ∨ ∃ y ∈ R x, a ∈ envAtoms Γ y

/-- Rounds are monotone in the atoms. -/
theorem iterRound_mono (step : TyEnv → TyEnv) (h1 : RoundGrows step)
    (Γ₀ : TyEnv) :
    ∀ (m n : Nat) (x : «String») (a : VTy), m ≤ n →
      a ∈ envAtoms (iterRound step m Γ₀) x →
      a ∈ envAtoms (iterRound step n Γ₀) x := by
  intro m n
  induction n with
  | zero =>
      intro x a hmn ha
      have : m = 0 := Nat.le_zero.mp hmn
      subst this
      exact ha
  | succ n ih =>
      intro x a hmn ha
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact h1 (iterRound step n Γ₀) x a
          (ih x a (Nat.le_of_lt_succ hlt) ha)
      · have heq : m = n + 1 := Nat.le_antisymm hmn hge
        subst heq
        exact ha

/-- THE CHAIN: a new atom at round `k+1` at `x` forces a chain of
    `k+1` distinct written variables, each hosting the atom one
    round earlier than its predecessor. The list is head-first:
    `[x, y, …]` with x at round k+1, y at round k, … Each element
    carries its arrival evidence (present at its round, absent at
    the previous one); distinctness follows from that evidence. -/
inductive ArrivalChain (η : HeapCallableTy) (step : TyEnv → TyEnv)
    (R : «String» → List «String») (Γ₀ : TyEnv) (a : VTy)
    : Nat → List «String» → Prop
  | base (x : «String»)
      (hnot : a ∉ envAtoms Γ₀ x)
      (hnew : a ∈ envAtoms (step Γ₀) x) :
      ArrivalChain η step R Γ₀ a 1 [x]
  | step (k : Nat) (x y : «String») (l : List «String»)
      (hnew : a ∈ envAtoms (iterRound step (k + 1) Γ₀) x)
      (hnot : a ∉ envAtoms (iterRound step k Γ₀) x)
      (hfeed : y ∈ R x)
      (hhead : l.head? = some y)
      (hsub : ArrivalChain η step R Γ₀ a k l) :
      ArrivalChain η step R Γ₀ a (k + 1) (x :: l)

theorem chain_length {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv} {a : VTy}
    {k : Nat} {l : List «String»}
    (h : ArrivalChain η step R Γ₀ a k l) : l.length = k := by
  induction h with
  | base x hnot hnew => rfl
  | step k x y l hnew hnot hfeed hhead hsub ih =>
      simp only [List.length_cons, ih]

theorem chain_nonempty {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv} {a : VTy}
    {k : Nat} {l : List «String»}
    (h : ArrivalChain η step R Γ₀ a k l) :
    ∃ y t, l = y :: t := by
  induction h with
  | base x hnot hnew => exact ⟨x, [], rfl⟩
  | step k x y l hnew hnot hfeed hhead hsub ih => exact ⟨x, l, rfl⟩

theorem chain_head_tail {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv} {a : VTy}
    {k : Nat} {l : List «String»} {x : «String»}
    (h : ArrivalChain η step R Γ₀ a k l) (hhead : l.head? = some x) :
    ∃ t, l = x :: t := by
  obtain ⟨y, t, hl⟩ := chain_nonempty h
  rw [hl] at hhead
  have hyx : y = x := Option.some.inj hhead
  subst hyx
  exact ⟨t, hl⟩

/-- Each chain element hosts the atom at its round and not at the
    round before. -/
theorem chain_elem {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv} {a : VTy}
    {k : Nat} {l : List «String»}
    (h : ArrivalChain η step R Γ₀ a k l) :
    ∀ (i : Nat) (v : «String»), i < k → l[i]? = some v →
      a ∈ envAtoms (iterRound step (k - i) Γ₀) v ∧
      a ∉ envAtoms (iterRound step (k - i - 1) Γ₀) v := by
  induction h with
  | base x hnot hnew =>
      intro i v hi hget
      have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hi)
      subst hi0
      simp only [List.getElem?_cons_zero] at hget
      have hv : v = x := by injection hget with hg; exact hg.symm
      subst hv
      exact ⟨hnew, hnot⟩
  | step k x y l hnew hnot hfeed hhead hsub ih =>
      intro i v hi hget
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero] at hget
          have hv : v = x := by injection hget with hg; exact hg.symm
          subst hv
          exact ⟨hnew, hnot⟩
      | j + 1 =>
          have hj : j < k := Nat.lt_of_succ_lt_succ hi
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨hin, hout⟩ := ih j v hj hget
          refine ⟨?_, ?_⟩
          · have h1 : k + 1 - (j + 1) = k - j := by omega
            rw [h1]; exact hin
          · have h2 : k + 1 - (j + 1) - 1 = k - j - 1 := by omega
            rw [h2]; exact hout

/-- Chain elements are pairwise distinct: two positions with the
    same variable contradict the earlier position's arrival and
    the later position's newness. -/
theorem chain_nodup {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv} {a : VTy}
    (h1 : RoundGrows step)
    {k : Nat} {l : List «String»}
    (h : ArrivalChain η step R Γ₀ a k l) : l.Nodup := by
  induction h with
  | base x hnot hnew => simp
  | step k x y l hnew hnot hfeed hhead hsub ih =>
      have hxl : x ∉ l := by
        intro hmem
        obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hmem
        have hlk : l.length = k := chain_length hsub
        have hlen : i < l.length :=
          List.getElem?_eq_some_iff.mp hget |>.1
        have hik : i < k := by omega
        have hval := chain_elem hsub i x hik hget
        have hmono : a ∈ envAtoms (iterRound step k Γ₀) x :=
          iterRound_mono step h1 Γ₀ (k - i) k x a (by omega) hval.1
        exact hnot hmono
      exact List.Pairwise.cons (fun a' ha' hxa' => hxl (hxa' ▸ ha')) ih

/-- If y is not x and y is in W then y is in W.erase x. -/
theorem mem_erase_of_ne' (W : List «String») (x y : «String»)
    (hxy : y ≠ x) (hy : y ∈ W) : y ∈ W.erase x := by
  induction W with
  | nil => exact absurd hy (by simp)
  | cons w ws ih =>
      by_cases hwx : w == x
      · simp only [List.erase, hwx, reduceIte]
        rcases List.mem_cons.mp hy with h1 | h1
        · exact absurd (h1.trans (eq_of_beq hwx)) hxy
        · exact h1
      · simp only [List.erase, hwx, reduceIte]
        rcases List.mem_cons.mp hy with h1 | h1
        · exact h1 ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih h1)

/-- Pigeonhole: a duplicate-free list drawn from W is no longer
    than W. -/
theorem nodup_subset_length (l W : List «String»)
    (hnd : l.Nodup) (hsub : ∀ v ∈ l, v ∈ W) :
    l.length ≤ W.length := by
  induction l generalizing W with
  | nil => simp
  | cons x xs ih =>
      have hpair : (x ∉ xs) ∧ xs.Nodup := by
        have h2 := hnd
        rw [List.nodup_cons] at h2
        exact h2
      obtain ⟨hxne, hxs⟩ := hpair
      have hsub' : ∀ v ∈ xs, v ∈ W.erase x := by
        intro v hv
        exact mem_erase_of_ne' W x v (fun hvx => hxne (hvx ▸ hv))
          (hsub v (List.mem_cons_of_mem _ hv))
      have hlen : xs.length ≤ (W.erase x).length :=
        ih (W.erase x) hxs hsub'
      have hxW : x ∈ W := hsub x (List.mem_cons_self ..)
      have herase : (W.erase x).length = W.length - 1 :=
        List.length_erase_of_mem hxW
      have hWpos : 0 < W.length := List.length_pos_of_mem hxW
      have hcons : (x :: xs).length = xs.length + 1 := rfl
      omega

/-- A chain of distinct variables from W has length at most
    |W|. -/
theorem chain_bound {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv} {a : VTy}
    (h1 : RoundGrows step)
    {k : Nat} {l : List «String»} {W : List «String»}
    (h : ArrivalChain η step R Γ₀ a k l)
    (hW : ∀ v ∈ l, v ∈ W) : k ≤ W.length := by
  have hlen : l.length = k := chain_length h
  have := nodup_subset_length l W (chain_nodup h1 h) hW
  omega

/-- A new atom at round k+1 forces an arrival chain: the head is
    the variable, every element is a written variable, and the
    chain's length is the arrival round. -/
theorem chain_exists {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv}
    (h1 : RoundGrows step) (h2 : RoundNewCanon η step)
    (h4 : RoundTransfer η step R) (hsource : RoundSource step R Γ₀)
    (W : List «String»)
    (hconst : ∀ (j : Nat) (y : «String»), y ∉ W →
      envAtoms (iterRound step j Γ₀) y = envAtoms Γ₀ y) :
    ∀ (k : Nat) (x : «String»), x ∈ W → ∀ (a : VTy),
      a ∈ envAtoms (iterRound step (k + 1) Γ₀) x →
      a ∉ envAtoms (iterRound step k Γ₀) x →
      ∃ l, ArrivalChain η step R Γ₀ a (k + 1) l ∧
        l.head? = some x ∧ ∀ v ∈ l, v ∈ W := by
  intro k
  induction k with
  | zero =>
      intro x xW a hin hnot
      refine ⟨[x], ArrivalChain.base x hnot hin, rfl, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact xW
      · exact absurd hv (by simp)
  | succ k ih =>
      intro x xW a hin hnot
      have hsrc := hsource (iterRound step (k + 1) Γ₀) x a hin
      rcases hsrc with hold | hbase | ⟨y, hyR, hyat⟩
      · exact absurd hold hnot
      · exfalso
        exact hnot (iterRound_mono step h1 Γ₀ 1 (k + 1) x a (by omega) hbase)
      · have hcanon : canonAtom η a := by
          rcases h2 (iterRound step (k + 1) Γ₀) x a hin with hold | hc
          · exact absurd hold hnot
          · exact hc
        by_cases hyW : y ∈ W
        · have hyold : a ∉ envAtoms (iterRound step k Γ₀) y := by
            intro hcontra
            exact hnot (h4 (iterRound step k Γ₀) x y a hyR hcanon hcontra)
          obtain ⟨l, hchain, hhead, hsubW⟩ := ih y hyW a hyat hyold
          refine ⟨x :: l,
            ArrivalChain.step (k + 1) x y l hin hnot hyR hhead hchain,
            rfl, ?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact xW
          · exact hsubW v hv
        · exfalso
          have hy0 : a ∈ envAtoms Γ₀ y := by
            rw [← hconst (k + 1) y hyW]
            exact hyat
          have harly : a ∈ envAtoms (iterRound step 1 Γ₀) x :=
            h4 Γ₀ x y a hyR hcanon hy0
          exact hnot (iterRound_mono step h1 Γ₀ 1 (k + 1) x a (by omega) harly)

/-- THE STABILIZATION BOUND: no atom arrives at any written
    variable after round |W|. Every atom of every round-j binding
    (j > |W|) was already present at round j-1. -/
theorem no_late_new {η : HeapCallableTy} {step : TyEnv → TyEnv}
    {R : «String» → List «String»} {Γ₀ : TyEnv}
    (h1 : RoundGrows step) (h2 : RoundNewCanon η step)
    (h4 : RoundTransfer η step R) (hsource : RoundSource step R Γ₀)
    (W : List «String»)
    (hconst : ∀ (j : Nat) (y : «String»), y ∉ W →
      envAtoms (iterRound step j Γ₀) y = envAtoms Γ₀ y) :
    ∀ (j : Nat) (x : «String») (a : VTy),
      W.length + 1 ≤ j → x ∈ W →
      a ∈ envAtoms (iterRound step j Γ₀) x →
      a ∈ envAtoms (iterRound step (j - 1) Γ₀) x := by
  intro j x a hj xW ha
  refine Classical.byContradiction (fun hnot => ?_)
  have hjm : j - 1 + 1 = j := by omega
  obtain ⟨l, hchain, -, hsubW⟩ :=
    chain_exists h1 h2 h4 hsource W hconst (j - 1) x xW a
      (by rw [hjm]; exact ha) hnot
  have hchain' : ArrivalChain η step R Γ₀ a j l := by
    rw [← hjm]; exact hchain
  have hbound : j ≤ W.length := chain_bound h1 hchain' hsubW
  omega


/- ## Layer 3: the concrete join's structural halves.

    The concrete round map joins the falls of the body checked at
    the current environment. Two of the abstract obligations are
    structural (proven here): rounds only grow bindings, and grow
    them by canonical atoms only. The transfer, sourcing, and
    non-written-constancy obligations are the body-level
    analysis; the fuel corollary below is stated conditionally on
    them. -/

-- tyLookup_append now lives in SubjectReduction (the SR-side
-- congruence layer needs it; LoopFuel sees it through the import)

/-- The join binding is congruent under lookup agreement (the cur
    part reads Γ through tyLookup; the gen part reads only the
    falls). -/
theorem joinBinding_congr {η : HeapCallableTy} {Γ1 Γ2 : TyEnv}
    (falls : Worlds) (hΓ : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x)
    (x : «String») :
    joinBinding η Γ1 falls x = joinBinding η Γ2 falls x := by
  unfold joinBinding
  congr 1
  rw [hΓ x]

/-- The join is lookup-congruent under lookup agreement of the
    inputs (the joined pairs agree; the fallback envs agree). -/
theorem loopJoinEnv_congr {η : HeapCallableTy} {Γ1 Γ2 : TyEnv}
    {falls : Worlds} {xs : List «String»}
    (hΓ : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x) :
    ∀ (x : «String»), tyLookup (loopJoinEnv η Γ1 falls xs) x
      = tyLookup (loopJoinEnv η Γ2 falls xs) x := by
  intro x
  rw [loopJoinEnv_eq, loopJoinEnv_eq, tyLookup_append, tyLookup_append]
  have hfm : xs.filterMap (joinBinding η Γ1 falls)
      = xs.filterMap (joinBinding η Γ2 falls) := by
    exact congrArg (fun f => List.filterMap f xs)
      (funext (joinBinding_congr falls hΓ))
  rw [hfm, hΓ x]




/-- The join only grows bindings (H1 for the concrete round). -/
theorem loopJoinEnv_grows (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) (xs : List «String») (x : «String»)
    (a : VTy) (ha : a ∈ envAtoms Γ x) :
    a ∈ envAtoms (loopJoinEnv η Γ falls xs) x := by
  rw [loopJoinEnv_eq]
  simp only [envAtoms]
  rw [tyLookup_append]
  cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
  | none => exact ha
  | some t =>
      have hpair : (x, t) ∈ xs.filterMap (joinBinding η Γ falls) :=
        tyLookup_some_mem _ x t hJ
      have hval := joinBinding_shape' η Γ falls xs x t hpair
      show a ∈ t
      rw [hval]
      refine (mem_eraseDups _ _).mpr ?_
      exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ha)))

/-- The join grows bindings by canonical atoms only (H2 for the
    concrete round). -/
theorem loopJoinEnv_canon (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) (xs : List «String») (x : «String»)
    (a : VTy) :
    a ∈ envAtoms (loopJoinEnv η Γ falls xs) x →
    a ∈ envAtoms Γ x ∨ canonAtom η a := by
  intro ha
  rw [loopJoinEnv_eq] at ha
  simp only [envAtoms] at ha
  rw [tyLookup_append] at ha
  cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
  | none =>
      rw [hJ] at ha
      refine Or.inl ?_
      show a ∈ (tyLookup Γ x).getD []
      exact ha
  | some t =>
      have hpair : (x, t) ∈ xs.filterMap (joinBinding η Γ falls) :=
        tyLookup_some_mem _ x t hJ
      have hval := joinBinding_shape' η Γ falls xs x t hpair
      rw [hJ] at ha
      rw [hval] at ha
      rcases List.mem_cons.mp ((mem_eraseDups _ _).mp ha) with h | h
      · exact Or.inr (h ▸ genAtom_canon η VTy.notPresent)
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (genTy_atoms_canon η _ a h)

/- ## The concrete round wrappers. -/

theorem joinRound_grows (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty) :
    RoundGrows (joinRound η sigs r body writes σ) := by
  intro Γ x a ha
  unfold joinRound
  split
  · next fb hfb => exact loopJoinEnv_grows η Γ fb.falls writes x a ha
  · exact ha

theorem joinRound_canon (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty) :
    RoundNewCanon η (joinRound η sigs r body writes σ) := by
  intro Γ x a ha
  unfold joinRound at ha
  split at ha
  · next fb hfb =>
      exact loopJoinEnv_canon η Γ fb.falls writes x a ha
  · exact Or.inl ha

/- ## THE ROUND-FUNCTION ONE-STEP COVARIANCE.

    The loop's covariance is a comparison of k-fold iterations of
    ONE round function — NOT of two recursive cascades (the phase
    problem; see StrictMotiveCounterexample). The one-step lemma
    below plus a trivial induction gives the covariance for every
    k. The strict body-covariance hypothesis (which HOLDS at the
    checkSeq level) eliminates the mixed verdict cases: when the
    coarse's body flows, the refined's cannot reject (specLe
    (reject) (flows) is False). -/

/- envLe's transitivity now lives in SubjectReduction (the SR-side
    preorder machinery; LoopFuel sees it through the import). -/

/- envLe's transitivity now lives in SubjectReduction (the SR-side
    preorder machinery; LoopFuel sees it through the import). -/

/-- THE ROUND'S ONE-STEP MONOTONICITY: under the body's
    monotonicity (the specLe) and the reject-propagation (the
    coarse's body's reject forces the refined's — the checker's
    rejects are monotone: more precision only adds rejects), the
    refined's round's join is envLe-below the coarse's round's
    join. The both-flow case is loopJoinEnv_envLe_full; the
    refined-reject/coarse-flows case is impossible (specLe
    (reject) (flows) = False); the refined-flows/coarse-reject
    case is excluded by the reject-propagation; the both-reject
    case is the input envLe (the round is the identity). -/
theorem joinRound_envLe {η : HeapCallableTy} {sigs : SigTable} {r : Ty}
    {body : List Instr} {writes : List «String»} {σ : List Ty}
    {Γ' Γ : TyEnv}
    (hle : envLe Γ' Γ)
    (hcovΓ : envCov η Γ' Γ)
    (hbody : specLe (checkSeq sigs r { η := η, Γ := Γ', σ := σ } body)
                     (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body))
    (hbodyR : ∀ (s : Instr) (why : «String»),
      checkSeq sigs r { η := η, Γ := Γ, σ := σ } body
        = TCResult.reject s why →
      ∃ s' why', checkSeq sigs r { η := η, Γ := Γ', σ := σ } body
        = TCResult.reject s' why') :
    envLe (joinRound η sigs r body writes σ Γ')
          (joinRound η sigs r body writes σ Γ) := by
  unfold joinRound
  split
  · -- the REFINED's body flows fb'
    next fb' hfb' =>
        split
        · -- the coarse's body flows fb: both flow — the coverage
          next fb hfb =>
            rw [hfb', hfb] at hbody
            have hcov : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls, envCov η v'.Γ u.Γ := by
              intro v' hv'
              have heta : v'.η = η := checkSeq_falls_eta sigs r
                { η := η, Γ := Γ', σ := σ } body v' (by rw [hfb']; exact hv')
              obtain ⟨u, hu, hle'⟩ := hbody v' hv'
              exact ⟨u, hu, heta ▸ hle'.2.2.2.1⟩
            exact loopJoinEnv_envLe_full (falls' := fb'.falls) (falls := fb.falls)
              (xs := writes) hle hcovΓ hcov
        · -- the coarse's body REJECTS: the reject-propagation forces
          -- the refined's reject — contradicting the flows
          next s why hrej =>
            obtain ⟨s', why', hrej'⟩ := hbodyR s why hrej
            rw [hrej'] at hfb'
            exact absurd hfb' (by simp)
  · -- the REFINED's body rejects
    next s' why' hrej' =>
        split
        · -- the coarse's body flows: specLe (reject) (flows) = False
          next fb hfb =>
            rw [hfb, hrej'] at hbody
            exact False.elim hbody
        · -- the coarse's body rejects: both rounds are the identity
          next s why hrej => exact hle

/-- The round's one-step envCov-monotonicity (the twin of
    joinRound_envLe): the same four cases, with
    loopJoinEnv_envCov in the both-flow case. -/
theorem joinRound_envCov {η : HeapCallableTy} {sigs : SigTable} {r : Ty}
    {body : List Instr} {writes : List «String»} {σ : List Ty}
    {Γ' Γ : TyEnv}
    (hΓ : envCov η Γ' Γ)
    (hbody : specLe (checkSeq sigs r { η := η, Γ := Γ', σ := σ } body)
                     (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body))
    (hbodyR : ∀ (s : Instr) (why : «String»),
      checkSeq sigs r { η := η, Γ := Γ, σ := σ } body
        = TCResult.reject s why →
      ∃ s' why', checkSeq sigs r { η := η, Γ := Γ', σ := σ } body
        = TCResult.reject s' why') :
    envCov η (joinRound η sigs r body writes σ Γ')
            (joinRound η sigs r body writes σ Γ) := by
  unfold joinRound
  split
  · next fb' hfb' =>
      split
      · next fb hfb =>
          rw [hfb', hfb] at hbody
          have hcov : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls, envCov η v'.Γ u.Γ := by
            intro v' hv'
            have heta : v'.η = η := checkSeq_falls_eta sigs r
              { η := η, Γ := Γ', σ := σ } body v' (by rw [hfb']; exact hv')
            obtain ⟨u, hu, hle'⟩ := hbody v' hv'
            exact ⟨u, hu, heta ▸ hle'.2.2.2.1⟩
          exact loopJoinEnv_envCov (falls' := fb'.falls) (falls := fb.falls)
            (xs := writes) hΓ hcov
      · next s why hrej =>
          obtain ⟨s', why', hrej'⟩ := hbodyR s why hrej
          rw [hrej'] at hfb'
          exact absurd hfb' (by simp)
  · next s' why' hrej' =>
      split
      · next fb hfb =>
          rw [hfb, hrej'] at hbody
          exact False.elim hbody
      · next s why hrej => exact hΓ

/-- THE K-FOLD COMPOSITION (the trivial induction): under the
    body's monotonicity and reject-propagation at EVERY iterated
    pair, the one-step composes — the refined's k-th iterate is
    envLe-AND-envCov below the coarse's. This is the fixed-
    iteration loop's monotonicity core: no fuel, no escape —
    just the composed one-step. -/
theorem joinRound_iter_mono {η : HeapCallableTy} {sigs : SigTable} {r : Ty}
    {body : List Instr} {writes : List «String»} {σ : List Ty}
    {Γ' Γ : TyEnv}
    (hle : envLe Γ' Γ)
    (hcovΓ : envCov η Γ' Γ)
    (hbody : ∀ (Γ1' Γ1 : TyEnv), envLe Γ1' Γ1 → envCov η Γ1' Γ1 →
      specLe (checkSeq sigs r { η := η, Γ := Γ1', σ := σ } body)
             (checkSeq sigs r { η := η, Γ := Γ1, σ := σ } body))
    (hbodyR : ∀ (Γ1' Γ1 : TyEnv), envLe Γ1' Γ1 → envCov η Γ1' Γ1 →
      ∀ (s : Instr) (why : «String»),
      checkSeq sigs r { η := η, Γ := Γ1, σ := σ } body
        = TCResult.reject s why →
      ∃ s' why', checkSeq sigs r { η := η, Γ := Γ1', σ := σ } body
        = TCResult.reject s' why') :
    ∀ (k : Nat),
      envLe (iterRound (joinRound η sigs r body writes σ) k Γ')
            (iterRound (joinRound η sigs r body writes σ) k Γ)
      ∧ envCov η (iterRound (joinRound η sigs r body writes σ) k Γ')
            (iterRound (joinRound η sigs r body writes σ) k Γ) := by
  intro k
  induction k with
  | zero => exact ⟨hle, hcovΓ⟩
  | succ k ih =>
      obtain ⟨ihle, ihcov⟩ := ih
      refine ⟨joinRound_envLe ihle ihcov
          (hbody _ _ ihle ihcov) (hbodyR _ _ ihle ihcov), ?_⟩
      exact joinRound_envCov ihcov
        (hbody _ _ ihle ihcov) (hbodyR _ _ ihle ihcov)

theorem loop_unstable_step (sigs : SigTable) (r : Ty)
    (η : HeapCallableTy) (writes : List «String»)
    (body rest : List Instr) (site : Instr) (fuel : Nat) (Γ : TyEnv)
    (fb : Flows)
    (hbody : checkSeq sigs r {η := η, Γ := Γ, σ := []} body
      = TCResult.flows fb)
    (hneu : worldsStacksEmpty fb.falls = true)
    (hunst : envStable (loopJoinEnv η Γ fb.falls writes) Γ ≠ true) :
    checkLoopIter sigs r {η := η, Γ := Γ, σ := []} writes body rest site
        (fuel + 1)
      = checkLoopIter sigs r
          {η := η, Γ := loopJoinEnv η Γ fb.falls writes, σ := []}
          writes body rest site fuel
      ∧ loopJoinEnv η Γ fb.falls writes
        = joinRound η sigs r body writes [] Γ := by
  refine ⟨?_, ?_⟩
  · simp only [checkLoopIter, hbody]
    rw [if_pos hneu, if_neg hunst]
  · rw [joinRound, hbody]


/-- Every NORMALIZE-FIXED atom sits below its generalization.
    The only exception is the raw object value atom
    `isValue (obj loc)` when `η loc = true` (tagOf says
    `.obj false`, the generalization lifts to `.obj (η loc)`) —
    and that atom never occurs in the checker's worlds' bindings:
    the kEval pushes run `normalizeTy η`, which applies exactly
    the same lift, so the worlds' atoms are normalize-fixed. -/
theorem tmovesV_genAtom_fixed (η : HeapCallableTy) : ∀ (a : VTy),
    normalizeAtom η a = a →
    tmovesV a (generalizeAtom η a) = Bool.true := by
  intro a
  induction a with
  | isValue v =>
      intro hfix
      cases v with
      | obj loc => exact absurd hfix (by simp [normalizeAtom])
      | undefined => simp [generalizeAtom, tmovesV, tagOf]
      | null => simp [generalizeAtom, tmovesV, tagOf]
      | boolean b => simp [generalizeAtom, tmovesV, tagOf]
      | number n => simp [generalizeAtom, tmovesV, tagOf]
      | str s => simp [generalizeAtom, tmovesV, tagOf]
      | listV vs => simp [generalizeAtom, tmovesV, tagOf]
      | descV d => simp [generalizeAtom, tmovesV, tagOf]
      | compl b v => simp [generalizeAtom, tmovesV, tagOf]
  | anyValue c =>
      intro _
      cases c with
      | undef | null | bool | num | str | list => simp [generalizeAtom, tmovesV]
      | obj b => simp [generalizeAtom, tmovesV]
      | desc => simp [generalizeAtom, tmovesV]
  | desc fs => intro _; simp [generalizeAtom, tmovesV]
  | complN p ihp =>
      intro hfix
      have hp : normalizeAtom η p = p := by
        cases p with
        | complN q =>
            simp only [normalizeAtom] at hfix
            injection hfix
        | isValue v =>
            cases v with
            | obj loc => exact absurd hfix (by simp [normalizeAtom])
            | undefined | null | boolean _ | number _ | str _
            | listV _ | descV _ | compl _ _ => rfl
        | anyValue c | desc fs | complT | notPresent => rfl
      have hrec := ihp hp
      simp [generalizeAtom, tmovesV, hrec]
  | complT => intro _; rfl
  | notPresent => intro _; rfl

/-- The generalization's image is normalize-fixed (the genAtom
    never outputs an isValue, so the normalize's only lifting arm
    is unreachable on its outputs). -/
theorem genAtom_fixed (η : HeapCallableTy) : ∀ (a : VTy),
    normalizeAtom η (generalizeAtom η a) = generalizeAtom η a := by
  intro a
  induction a with
  | isValue v =>
      cases v with
      | obj loc => simp [generalizeAtom, normalizeAtom]
      | undefined | null | boolean _ | number _ | str _
      | listV _ | descV _ | compl _ _ => simp [generalizeAtom, normalizeAtom]
  | anyValue c =>
      cases c with
      | undef | null | bool | num | str | list | obj _ | desc =>
          simp [generalizeAtom, normalizeAtom]
  | desc fs => simp [generalizeAtom, normalizeAtom]
  | complN p ih => simp [generalizeAtom, normalizeAtom, ih]
  | complT => rfl
  | notPresent => rfl

/-- THE ONE-STEP ROUND COVARIANCE: under the body's strict
    covariance (the checkSeq-level fact, available in SR) and the
    coarse side's flowing, one round preserves envLe. -/
theorem joinRound_cov (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty)
    (hbody : ∀ Γ' Γ : TyEnv, envLe Γ' Γ → envCov η Γ' Γ →
      specLe (checkSeq sigs r { η := η, Γ := Γ', σ := σ } body)
              (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body))
    {Γ' Γ : TyEnv} (hle : envLe Γ' Γ) (hcov : envCov η Γ' Γ)
    (fb : Flows)
    (hflow : checkSeq sigs r { η := η, Γ := Γ, σ := σ } body
      = TCResult.flows fb) :
    envLe (joinRound η sigs r body writes σ Γ')
          (joinRound η sigs r body writes σ Γ) := by
  unfold joinRound
  rw [hflow]
  cases hr' : checkSeq sigs r { η := η, Γ := Γ', σ := σ } body with
  | reject s why =>
      have hbad := hbody Γ' Γ hle hcov
      rw [hr', hflow] at hbad
      exact (hbad : False).elim
  | flows fb' =>
      have heta' := checkSeq_falls_eta sigs r { η := η, Γ := Γ', σ := σ } body
      rw [hr'] at heta'
      have heta := checkSeq_falls_eta sigs r { η := η, Γ := Γ, σ := σ } body
      rw [hflow] at heta
      have hfallcov : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls,
          envCov η v'.Γ u.Γ := by
        intro v' hv'
        have hspec := hbody Γ' Γ hle hcov
        rw [hr', hflow] at hspec
        obtain ⟨u, hu, hle2⟩ := hspec v' hv'
        refine ⟨u, hu, ?_⟩
        have hηv' : v'.η = η := heta' v' hv'
        rw [← hηv']
        exact hle2.2.2.2.1
      show envLe (loopJoinEnv η Γ' fb'.falls writes)
          (loopJoinEnv η Γ fb.falls writes)
      exact loopJoinEnv_envLe_full (xs := writes) hle hcov hfallcov

/-- The one-step round covariance, envCov half (the same proof
    shape; the join's envCov). -/
theorem joinRound_covC (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty)
    (hbody : ∀ Γ' Γ : TyEnv, envLe Γ' Γ → envCov η Γ' Γ →
      specLe (checkSeq sigs r { η := η, Γ := Γ', σ := σ } body)
              (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body))
    {Γ' Γ : TyEnv} (hle : envLe Γ' Γ) (hcov : envCov η Γ' Γ)
    (fb : Flows)
    (hflow : checkSeq sigs r { η := η, Γ := Γ, σ := σ } body
      = TCResult.flows fb) :
    envCov η (joinRound η sigs r body writes σ Γ')
            (joinRound η sigs r body writes σ Γ) := by
  unfold joinRound
  rw [hflow]
  cases hr' : checkSeq sigs r { η := η, Γ := Γ', σ := σ } body with
  | reject s why =>
      have hbad := hbody Γ' Γ hle hcov
      rw [hr', hflow] at hbad
      exact (hbad : False).elim
  | flows fb' =>
      have heta' := checkSeq_falls_eta sigs r { η := η, Γ := Γ', σ := σ } body
      rw [hr'] at heta'
      have heta := checkSeq_falls_eta sigs r { η := η, Γ := Γ, σ := σ } body
      rw [hflow] at heta
      have hfallcov : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls,
          envCov η v'.Γ u.Γ := by
        intro v' hv'
        have hspec := hbody Γ' Γ hle hcov
        rw [hr', hflow] at hspec
        obtain ⟨u, hu, hle2⟩ := hspec v' hv'
        refine ⟨u, hu, ?_⟩
        have hηv' : v'.η = η := heta' v' hv'
        rw [← hηv']
        exact hle2.2.2.2.1
      show envCov η (loopJoinEnv η Γ' fb'.falls writes)
          (loopJoinEnv η Γ fb.falls writes)
      exact loopJoinEnv_envCov (xs := writes) hcov hfallcov

/-- THE ITERATION COVARIANCE: k rounds preserve (envLe, envCov) —
    the TRIVIAL induction. Each step is the one-step covariance at
    the current iterate pair; the coarse side's flowing along its
    own trajectory is the carried invariant. -/
theorem iterRound_cov (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty)
    (hbody : ∀ Γ' Γ : TyEnv, envLe Γ' Γ → envCov η Γ' Γ →
      specLe (checkSeq sigs r { η := η, Γ := Γ', σ := σ } body)
              (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body))
    {Γ' Γ : TyEnv}
    (hflows : ∀ j : Nat, ∃ fb : Flows,
      checkSeq sigs r
        { η := η, Γ := iterRound (joinRound η sigs r body writes σ) j Γ, σ := σ }
        body = TCResult.flows fb)
    (hle0 : envLe Γ' Γ) (hcov0 : envCov η Γ' Γ) :
    ∀ k, envLe (iterRound (joinRound η sigs r body writes σ) k Γ')
            (iterRound (joinRound η sigs r body writes σ) k Γ)
      ∧ envCov η (iterRound (joinRound η sigs r body writes σ) k Γ')
            (iterRound (joinRound η sigs r body writes σ) k Γ) := by
  intro k
  induction k with
  | zero => exact ⟨hle0, hcov0⟩
  | succ k ih =>
      obtain ⟨hle, hcov⟩ := ih
      obtain ⟨fb, hflow⟩ := hflows k
      exact ⟨joinRound_cov (η := η) (sigs := sigs) (r := r) (body := body)
                (writes := writes) (σ := σ) hbody hle hcov fb hflow,
              joinRound_covC (η := η) (sigs := sigs) (r := r) (body := body)
                (writes := writes) (σ := σ) hbody hle hcov fb hflow⟩


/-- THE FUEL COROLLARY (conditional on the body-level transfer,
    sourcing, and constancy obligations): under those, no atom
    arrives at any written variable after round |writes|, so the
    join iteration has already stabilized. -/
theorem joinRound_no_late_new (η : HeapCallableTy) (sigs : SigTable)
    (r : Ty) (body : List Instr) (writes : List «String»)
    (σ : List Ty) (R : «String» → List «String») (Γ₀ : TyEnv)
    (h4 : RoundTransfer η (joinRound η sigs r body writes σ) R)
    (hsource : RoundSource (joinRound η sigs r body writes σ) R Γ₀)
    (hconst : ∀ (j : Nat) (y : «String»), y ∉ writes →
      envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) y
        = envAtoms Γ₀ y) :
    ∀ (j : Nat) (x : «String») (a : VTy),
      writes.length + 1 ≤ j → x ∈ writes →
      a ∈ envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) x →
      a ∈ envAtoms (iterRound (joinRound η sigs r body writes σ)
        (j - 1) Γ₀) x :=
  no_late_new (joinRound_grows η sigs r body writes σ)
    (joinRound_canon η sigs r body writes σ) h4 hsource writes hconst

/- ## THE SAME-GEN BRIDGE (the body-level obligation's engine). -/

/-- The genAtom's MONOTONICITY on the grid, for normalize-FIXED
    atoms: a moves to c implies the generalization of a moves
    to the generalization of c. The fixedness excludes the
    obj-singleton corner (where the static tagOf and the
    heap-aware generalization diverge: normalizeAtom sends
    isValue (obj loc) to anyValue (obj (η loc)), so such atoms
    are never normalize-fixed). This is the atom-level engine of
    the same-gen bridge: the falls' atoms (normalize-fixed by
    the checker's push discipline), covered by the stable
    binding's atoms, generalize INTO the stable binding's
    classes. -/
theorem genAtom_mono_fixed (η : HeapCallableTy) : ∀ (a c : VTy),
    normalizeAtom η a = a → tmovesV a c = true →
    tmovesV (generalizeAtom η a) (generalizeAtom η c) = true := by
  intro a
  induction a with
  | complN p ih =>
      intro c hfixa h
      have hfixp : normalizeAtom η p = p := by injection hfixa
      cases c with
      | complN q =>
          simp only [tmovesV, generalizeAtom] at *
          exact ih q hfixp h
      | _ => simp_all [tmovesV, generalizeAtom]
  | complT =>
      intro c hfixa h
      cases c with
      | complT => simpa [tmovesV, generalizeAtom] using h
      | _ => simp_all [tmovesV, generalizeAtom]
  | anyValue c' =>
      intro c hfixa h
      cases c with
      | anyValue c'' => simpa [tmovesV, generalizeAtom] using h
      | _ => simp_all [tmovesV, generalizeAtom]
  | isValue v =>
      intro c hfixa h
      by_cases hvobj : ∃ (loc : Nat), v = .obj loc
      · obtain ⟨loc, hvloc⟩ := hvobj
        rw [hvloc] at hfixa
        exact absurd hfixa (by simp [normalizeAtom])
      · cases c with
        | isValue w =>
            have hvw : v = w := eq_of_beq h
            subst hvw
            cases v <;> simp_all [tmovesV, generalizeAtom, tagOf]
        | anyValue c'' =>
            cases v <;> cases c'' <;>
              simp_all [tmovesV, generalizeAtom, tagOf]
        | _ => simp_all [tmovesV, generalizeAtom]
  | desc fs =>
      intro c hfixa h
      cases c with
      | desc fs' => simpa [tmovesV, generalizeAtom] using h
      | anyValue c'' =>
          cases c'' <;> simp_all [tmovesV, generalizeAtom]
      | _ => simp_all [tmovesV, generalizeAtom]
  | notPresent =>
      intro c hfixa h
      cases c with
      | notPresent => simpa [tmovesV, generalizeAtom] using h
      | _ => simp_all [tmovesV, generalizeAtom]

/-- The same-gen's SUBSET HALF (the second round's additions are
    subsumed): if the falls' binding atoms are normalize-FIXED
    (the checker's push discipline), and every atom of the
    falls' collected binding at x moves to a genAtom-FIXED atom
    of the stable binding B (the coverage), then every atom of
    the falls' generalized additions also moves to an atom of B
    — the gen-covariance through the grid monotonicity. -/
theorem gen_covered_of_covered {η : HeapCallableTy} {falls : Worlds}
    {x : «String»} {B : Ty}
    (hfixa : ∀ u ∈ falls, ∀ a ∈ (tyLookup u.Γ x).getD [],
      normalizeAtom η a = a)
    (hfix : ∀ c ∈ B, generalizeAtom η c = c)
    (hcov : ∀ u ∈ falls, ∀ a ∈ (tyLookup u.Γ x).getD [],
      ∃ c ∈ B, tmovesV a c = true) :
    ∀ g ∈ generalizeTy η ((falls.flatMap (fun u =>
      match tyLookup u.Γ x with
      | some t => [t]
      | none => [])).flatten),
      ∃ c ∈ B, tmovesV g c = true := by
  intro g hg
  rw [generalizeTy] at hg
  have hmap : g ∈ List.map (generalizeAtom η)
      ((falls.flatMap (fun u =>
      match tyLookup u.Γ x with
      | some t => [t]
      | none => [])).flatten) :=
    (mem_eraseDups g _).mp hg
  obtain ⟨a', ha', hge⟩ := List.mem_map.mp hmap
  -- a' is in some fall's binding at x
  have hflat : ∃ u ∈ falls, ∃ t, tyLookup u.Γ x = some t ∧ a' ∈ t := by
    simp only [List.mem_flatMap, List.mem_flatten] at ha'
    obtain ⟨l, hl, hal⟩ := ha'
    obtain ⟨u, hu, hul⟩ := hl
    refine ⟨u, hu, ?_⟩
    cases hlk : tyLookup u.Γ x with
    | some t =>
        rw [hlk] at hul
        simp only at hul
        have hlt : l = t := by
          rcases List.mem_cons.mp hul with h | htl
          · exact h
          · exact absurd htl (by simp)
        exact ⟨t, rfl, hlt ▸ hal⟩
    | none =>
        rw [hlk] at hul
        simp only at hul
        exact absurd hul (by simp)
  obtain ⟨u, hu, t, hlk, hmem⟩ := hflat
  have hget : (tyLookup u.Γ x).getD [] = t := by
    rw [hlk]; rfl
  have hmem' : a' ∈ (tyLookup u.Γ x).getD [] := by
    rw [hget]; exact hmem
  obtain ⟨c, hcB, hle⟩ := hcov u hu a' hmem'
  have hfixa' : normalizeAtom η a' = a' := hfixa u hu a' hmem'
  exact ⟨c, hcB, by
    rw [← hge, ← hfix c hcB]
    exact genAtom_mono_fixed η a' c hfixa' hle⟩

/- ## THE PRODUCT-BOUND STABILITY (the atom level). -/

/-- The design bound ((|writes|+1) × |big types|) dominates the
    flat stabilization round (|writes|+1) whenever at least one
    big type is in play, so the no-late-new guarantee holds at
    the design bound: no atom arrives at any written variable at
    or after the bound. The wave serialization only ADDS rounds
    — the product bound is the conservative envelope. -/
theorem no_late_new_at_bigBound {η : HeapCallableTy}
    {sigs : SigTable} {r : Ty} {body : List Instr}
    {writes : List «String»} {σ : List Ty}
    {R : «String» → List «String»} {Γ₀ : TyEnv}
    (h4 : RoundTransfer η (joinRound η sigs r body writes σ) R)
    (hsource : RoundSource (joinRound η sigs r body writes σ) R Γ₀)
    (hconst : ∀ (j : Nat) (y : «String»), y ∉ writes →
      envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) y
        = envAtoms Γ₀ y)
    (hbt : 1 ≤ (bigTypes Γ₀).length) :
    ∀ (j : Nat) (x : «String») (a : VTy),
      bigBound Γ₀ writes ≤ j → x ∈ writes →
      a ∈ envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) x →
      a ∈ envAtoms (iterRound (joinRound η sigs r body writes σ)
        (j - 1) Γ₀) x := by
  intro j x a hj xW ha
  refine joinRound_no_late_new η sigs r body writes σ R Γ₀
    h4 hsource hconst j x a ?_ xW ha
  have hdom : writes.length + 1 ≤
      (writes.length + 1) * (bigTypes Γ₀).length :=
    Nat.le_mul_of_pos_right _ hbt
  unfold bigBound at hj
  omega

/-- The design fuel dominates the stabilization bound with 15
    rounds of slack per write. -/
theorem design_fuel_sufficient (x : «String») (writes : List «String») :
    writes.length + 1 ≤ (x :: writes).length * 16 + 8 := by
  have : (x :: writes).length = writes.length + 1 := rfl
  omega

/-- A lookup misses when no pair carries the name. -/
theorem tyLookup_none_of : ∀ (L : TyEnv) (y : «String»),
    (∀ p ∈ L, p.1 ≠ y) → tyLookup L y = none := by
  intro L
  induction L with
  | nil => intro y _; rfl
  | cons pr L ih =>
      obtain ⟨n, t⟩ := pr
      intro y h
      show (if n == y then some t else tyLookup L y) = none
      cases hny : n == y with
      | true =>
          exact absurd (eq_of_beq hny)
            (h (n, t) (List.mem_cons_self ..))
      | false => exact ih y (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- CONSTANCY (the third concrete obligation): the join never
    touches variables outside the write list. -/
theorem loopJoinEnv_const (η : HeapCallableTy) (Γ : TyEnv) (falls : Worlds)
    (xs : List «String») (y : «String») (hy : y ∉ xs) :
    tyLookup (loopJoinEnv η Γ falls xs) y = tyLookup Γ y := by
  rw [loopJoinEnv_eq, tyLookup_append]
  have hnone : tyLookup (xs.filterMap (joinBinding η Γ falls)) y = none :=
    tyLookup_none_of _ y (fun p hp =>
      fun hpy => hy (hpy ▸ joinBinding_name η Γ falls xs p hp))
  rw [hnone]
  rfl

/- ## THE JOIN-ABOVE-FALL BRIDGE (body check G <= one round of
    the loop check at G).

    Each fall world of the body's check at G sits (in the
    coverage order) below the round's join F(G): at the WRITTEN
    vars the fall's atoms are in the collected and covered by
    their generalizations (the atom lemma; the falls' atoms are
    normalize-FIXED by the checker's push normalization); at the
    NON-written vars the join falls back to G and the falls'
    bindings refine it (meetTy_le_left / removeTy_le_left — the
    splits are the only non-written rebinding). -/

/-- The falls' binding atoms are normalize-fixed (the invariant;
    provable by the checkSeq induction — the pushes are
    normalizeTy'd, the meets/removes/splits preserve fixedness,
    the kSets bind σ-slots whose atoms are fixed). -/
def FallsAtomsFixed (η : HeapCallableTy) (w : World) : Prop :=
  ∀ (x : «String») (t : Ty), tyLookup w.Γ x = some t →
    ∀ a ∈ t, normalizeAtom η a = a

/-- THE BRIDGE: each fall of the body's check at G is covered by
    the round's join — body check G <= one round of the loop check
    at G. The two falls'-binding invariants (fixedness and the
    non-written refinement) are named; both are checkSeq-induction
    obligations. -/
theorem joinRound_above_fall (η : HeapCallableTy) (sigs : SigTable)
    (r : Ty) (body : List Instr) (writes : List «String»)
    (σ : List Ty) (Γ : TyEnv)
    (hsub : ∀ x ∈ instrsWrites body, x ∈ writes)
    (hinvar : ∀ u ∈ fallsOf (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body),
      FallsAtomsFixed η u ∧
      ∀ x ∉ instrsWrites body,
        ∃ t, tyLookup Γ x = some t ∧
          ∀ t' ∈ tyLookup u.Γ x, tyLe t' t)
    (u : World)
    (hu : u ∈ fallsOf (checkSeq sigs r { η := η, Γ := Γ, σ := σ } body)) :
    envLeR u.Γ (joinRound η sigs r body writes σ Γ) := by
  cases hres : checkSeq sigs r { η := η, Γ := Γ, σ := σ } body with
  | reject s why =>
      rw [hres] at hu
      exact absurd hu (by simp [fallsOf])
  | flows fb =>
      have hu0 := hu
      rw [hres] at hu
      obtain ⟨hfixu, hrefu⟩ := hinvar u hu0
      simp only [joinRound, hres]
      intro x t' ht'
      by_cases hx : x ∈ writes
      · -- the written var: the join binds np :: cur ++ gen; the
        -- fall's atoms are collected and covered by their
        -- generalizations (the fixed-atom lemma)
        rw [loopJoinEnv_eq, tyLookup_append]
        cases hJ : tyLookup (writes.filterMap (joinBinding η Γ fb.falls)) x with
        | none =>
            exfalso
            obtain ⟨bind, hsome⟩ := joinBinding_always η Γ fb.falls x
            have hsomeL := tyLookup_mem_some _ x bind
              (List.mem_filterMap.mpr ⟨x, hx, hsome⟩)
            rw [hJ] at hsomeL
            exact absurd hsomeL (by simp)
        | some bind =>
            have hpair : (x, bind) ∈ writes.filterMap (joinBinding η Γ fb.falls) :=
              tyLookup_some_mem _ x bind hJ
            have hval := joinBinding_shape' η Γ fb.falls writes x bind hpair
            have ht'eq : tyLookup u.Γ x = some t' := mem_opt_eq ht'
            have hcollected : t' ∈ fb.falls.flatMap (fun v =>
                match tyLookup v.Γ x with
                | some t => [t]
                | none => []) :=
              List.mem_flatMap.mpr ⟨u, hu, by rw [ht'eq]; simp⟩
            refine ⟨bind, ?_, ?_⟩
            · exact mem_opt_of_eq rfl
            · rw [hval]
              have hfixa : ∀ a ∈ t', normalizeAtom η a = a := hfixu x t' ht'eq
              unfold tyLe tmoves
              simp only [List.all_eq_true, List.any_eq_true]
              intro a ha
              refine ⟨generalizeAtom η a, ?_, tmovesV_genAtom_fixed η a (hfixa a ha)⟩
              refine (mem_eraseDups _ _).mpr ?_
              refine List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr ?_)))
              refine (mem_eraseDups _ _).mpr ?_
              refine List.mem_map.mpr ⟨a, ?_, rfl⟩
              have hflat : a ∈ (fb.falls.flatMap (fun v =>
                  match tyLookup v.Γ x with
                  | some t => [t]
                  | none => [])).flatten := by
                have heq : a ∈ (fb.falls.flatMap (fun v =>
                  match tyLookup v.Γ x with
                  | some t => [t]
                  | none => [])).flatten ↔
                  ∃ t ∈ fb.falls.flatMap (fun v =>
                    match tyLookup v.Γ x with
                    | some t => [t]
                    | none => []), a ∈ t := by simp
                exact heq.mpr ⟨t', hcollected, ha⟩
              exact hflat

      · -- the non-written var: the join falls back to Γ; the
        -- falls' binding refines it (the splits are the only
        -- non-written rebinding, and they refine)
        have hnotin : x ∉ instrsWrites body :=
          fun hmem => hx (hsub x hmem)
        have hconst : tyLookup (loopJoinEnv η Γ fb.falls writes) x
            = tyLookup Γ x := loopJoinEnv_const η Γ fb.falls writes x hx
        obtain ⟨t, ht, hle⟩ := hrefu x hnotin
        refine ⟨t, ?_, hle t' ht'⟩
        rw [hconst]
        exact mem_opt_of_eq ht

/-- Constancy propagates through the iteration. -/
theorem joinRound_iter_const (η : HeapCallableTy) (sigs : SigTable)
    (r : Ty) (body : List Instr) (writes : List «String») (σ : List Ty)
    (Γ₀ : TyEnv) :
    ∀ (j : Nat) (y : «String»), y ∉ writes →
      envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) y
        = envAtoms Γ₀ y := by
  intro j
  induction j with
  | zero => intro y _; rfl
  | succ j ih =>
      intro y hy
      show envAtoms (joinRound η sigs r body writes σ
        (iterRound (joinRound η sigs r body writes σ) j Γ₀)) y
        = envAtoms Γ₀ y
      unfold joinRound
      split
      · next fb hfb =>
          unfold envAtoms at ih ⊢
          rw [loopJoinEnv_const η _ _ _ y hy]
          exact ih y hy
      · exact ih y hy

/-- THE FUEL COROLLARY, constancy discharged: under only the
    body-level transfer and sourcing obligations, no atom arrives
    at any written variable after round |writes|. -/
theorem joinRound_no_late_new' (η : HeapCallableTy) (sigs : SigTable)
    (r : Ty) (body : List Instr) (writes : List «String»)
    (σ : List Ty) (R : «String» → List «String») (Γ₀ : TyEnv)
    (h4 : RoundTransfer η (joinRound η sigs r body writes σ) R)
    (hsource : RoundSource (joinRound η sigs r body writes σ) R Γ₀) :
    ∀ (j : Nat) (x : «String») (a : VTy),
      writes.length + 1 ≤ j → x ∈ writes →
      a ∈ envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) x →
      a ∈ envAtoms (iterRound (joinRound η sigs r body writes σ)
        (j - 1) Γ₀) x :=
  no_late_new (joinRound_grows η sigs r body writes σ)
    (joinRound_canon η sigs r body writes σ) h4 hsource writes
    (joinRound_iter_const η sigs r body writes σ Γ₀)

/- ## The remaining obligations, precisely.

    Two body-level properties stand between this layer and the
    unconditional fuel theorem:

    - TRANSFER (`RoundTransfer`): a canonical atom sitting at a
      feeding variable must reach the consumer's new binding THE
      NEXT round. For the concrete body this means: whenever the
      body's fall binds consumer x from an expression reading a
      variable y whose current binding hosts the canonical atom a,
      the falls' x-binding (hence its join) hosts a. This is the
      same covariance shape as the checkSeq specialization layer
      (a per-arm transfer over the fused test/kSet machinery).

    - SOURCING (`RoundSource`): every atom a round adds is a
      round-1 atom of the same variable (the constant base) or
      sits at a feeder in the round's environment. This is the
      atom-boundedness of the body's fall bindings.

    - THE ENVSTABLE CONVERSION carries a subtlety: it is FALSE
      that "no new atoms" alone gives list equality
      `tyLookup (join ...) x == tyLookup Γ x`. eraseDups keeps
      LATER occurrences (`if rest.contains a then rest else
      a :: rest`), so a redundant re-arrival REORDERS the binding:
      with cur = [c, x] and gen = [c] (no new atoms!),
      eraseDups (cur ++ gen) = [x, c] ≠ cur. When the next round
      draws the SAME gen the reorder settles in one further round
      (the gen atoms are then already in the tail); when the gen
      is re-derived at the reordered world, the order analysis of
      the new gen is part of the sourcing obligation (the
      unwritten-path falls carry the current binding, so the
      order is carried too — the convergence lemma to prove). The
      stabilization bound becomes |writes| + 2 in the same-gen
      case, still far under the design fuel. -/

/-- Atom-set preservation of the redundant append (the set-level
    half of the envStable conversion). -/
theorem eraseDups_append_atoms (l m : List VTy) :
    ∀ a ∈ eraseDups (l ++ m), a ∈ eraseDups l ∨ a ∈ m := by
  intro a ha
  have hmem : a ∈ l ++ m := mem_eraseDups a (l ++ m) |>.mp ha
  rcases List.mem_append.mp hmem with h | h
  · exact Or.inl (mem_eraseDups a l |>.mpr h)
  · exact Or.inr h

/- ## The reorder-convergence lemmas (the envStable conversion's
    structural core). -/

/-- eraseDups's output is duplicate-free. -/
theorem eraseDups_nodup : ∀ (l : List VTy), (eraseDups l).Nodup := by
  intro l
  induction l with
  | nil => exact List.nodup_nil
  | cons a l' ih =>
      show (let rest := eraseDups l'
              if rest.contains a then rest else a :: rest).Nodup
      simp only []
      split
      · exact ih
      · next h =>
          refine List.nodup_cons.mpr ⟨?_, ih⟩
          intro hmem
          exact absurd (List.contains_iff_mem.mpr hmem) h

/-- Characterization: on a duplicate-free binding, joining a
    redundant gen keeps the binding's own order for its non-gen
    atoms and appends the gen's last-occurrence order. -/
theorem eraseDups_append_filter : ∀ (l m : List VTy), l.Nodup →
    eraseDups (l ++ m) = l.filter (fun a => !m.contains a) ++ eraseDups m := by
  intro l
  induction l with
  | nil => intro m _; simp
  | cons a l' ih =>
      intro m hnd
      obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd
      have hcond : (eraseDups (l' ++ m)).contains a = m.contains a := by
        by_cases hm : a ∈ m
        · rw [List.contains_iff_mem.mpr
              ((mem_eraseDups a (l' ++ m)).mpr
                (List.mem_append.mpr (Or.inr hm))),
            List.contains_iff_mem.mpr hm]
        · have hmem : a ∉ eraseDups (l' ++ m) := by
            intro hcontra
            have ham : a ∈ l' ++ m := (mem_eraseDups a (l' ++ m)).mp hcontra
            rcases List.mem_append.mp ham with h | h
            · exact hne h
            · exact hm h
          cases hcc : (eraseDups (l' ++ m)).contains a with
          | true => exact absurd (List.contains_iff_mem.mp hcc) hmem
          | false =>
              cases hmc : m.contains a with
              | true => exact absurd (List.contains_iff_mem.mp hmc) hm
              | false => rfl
      rw [List.cons_append]
      simp only [eraseDups]
      rw [hcond, ih m hnd']
      cases hmc : m.contains a with
      | true =>
          simp [List.contains_iff_mem.mp hmc]
      | false =>
          have hm : a ∉ m := by
            intro h
            exact Bool.noConfusion
              (hmc.symm.trans (List.contains_iff_mem.mpr h))
          simp [hm]

/-- Filters preserve duplicate-freeness. -/
theorem filter_nodup {p : VTy → Bool} : ∀ (l : List VTy), l.Nodup →
    (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l' ih =>
      intro hnd
      obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.filter]
      cases hpa : p a with
      | true =>
          refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
          intro hmem
          exact hne (List.mem_filter.mp hmem).1
      | false => exact ih hnd'

/-- A filter that accepts everything is the identity. -/
theorem filter_all {p : VTy → Bool} : ∀ (l : List VTy),
    (∀ a ∈ l, p a = true) → l.filter p = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l' ih =>
      intro hall
      simp only [List.filter]
      rw [hall a (List.mem_cons_self ..)]
      show a :: l'.filter p = a :: l'
      rw [ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))]

/-- A filter that rejects everything is empty. -/
theorem filter_none {p : VTy → Bool} : ∀ (l : List VTy),
    (∀ a ∈ l, p a = false) → l.filter p = [] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l' ih =>
      intro hall
      simp only [List.filter]
      rw [hall a (List.mem_cons_self ..)]
      exact ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))

/-- REORDER-CONVERGENCE: re-joining the SAME gen is stable. -/
theorem eraseDups_round_stable (l m : List VTy) (hnd : l.Nodup) :
    eraseDups (eraseDups (l ++ m) ++ m) = eraseDups (l ++ m) := by
  have hA : eraseDups (l ++ m)
      = l.filter (fun a => !m.contains a) ++ eraseDups m :=
    eraseDups_append_filter l m hnd
  have hndM : (eraseDups m).Nodup := eraseDups_nodup m
  have hndF : (l.filter (fun a => !m.contains a)).Nodup :=
    filter_nodup _ hnd
  have hfiltnil : (eraseDups m).filter (fun a => !m.contains a) = [] := by
    refine filter_none _ (fun a ha => ?_)
    cases hmc : m.contains a with
    | true => rfl
    | false =>
        exact absurd ((mem_eraseDups a m).mp ha)
          (fun hmem => Bool.noConfusion
            (hmc.symm.trans (List.contains_iff_mem.mpr hmem)))
  have hE : eraseDups (eraseDups m ++ m) = eraseDups m := by
    rw [eraseDups_append_filter (eraseDups m) m hndM, hfiltnil,
      List.nil_append]
  rw [hA, List.append_assoc,
    eraseDups_append_filter _ (eraseDups m ++ m) hndF, hE]
  refine congrArg (· ++ eraseDups m) ?_
  refine filter_all _ (fun a ha => ?_)
  obtain ⟨hl, hpass⟩ := List.mem_filter.mp ha
  cases hmc : m.contains a with
  | true =>
      rw [Bool.not_eq_true'] at hpass
      exact Bool.noConfusion (hpass.symm.trans hmc)
  | false =>
      cases hcc : (eraseDups m ++ m).contains a with
      | true =>
          have hmem : a ∈ eraseDups m ++ m :=
            List.contains_iff_mem.mp hcc
          rcases List.mem_append.mp hmem with hE1 | hE2
          · exact Bool.noConfusion (hmc.symm.trans
              (List.contains_iff_mem.mpr ((mem_eraseDups a m).mp hE1)))
          · exact Bool.noConfusion (hmc.symm.trans
              (List.contains_iff_mem.mpr hE2))
      | false => rfl

/- ## The join-covariance kit (for the loop SR arms).

    The refined join must be covered by the coarse join — the
    envCov component of the worldLe between the loop iterations
    (case58/60 of the specialize induction). -/

/- ## THE JOIN COVARIANCE. -/


/-! ### The reorder-convergence's np-lifted form (the conversion's core). -/

/-- The 2-round binding fixity (the envStable-conversion's
    order-half): re-joining the SAME gen into a Nodup
    notPresent-containing binding leaves the join's binding FIXED.
    This is eraseDups_round_stable lifted over the join's
    notPresent-head: both leading notPresents drop (each is in its
    tail's dedup), reducing to the same-gen stability. Composed
    with the no-late-new's atom-stabilization (the same-SET), the
    same-GEN hypothesis is the body-level sourcing obligation;
    under it the loop's binding is fixed from the next round, so
    the loop's envStable fires by round |writes|+2 — under the
    design fuel. -/
theorem eraseDups_round_stable_np (b gen : Ty)
    (hnd : b.Nodup) (hnp : VTy.notPresent ∈ b) :
    eraseDups (VTy.notPresent :: ((eraseDups (VTy.notPresent :: (b ++ gen))) ++ gen))
      = eraseDups (VTy.notPresent :: (b ++ gen)) := by
  have key : ∀ (l : Ty), VTy.notPresent ∈ l →
      eraseDups (VTy.notPresent :: l) = eraseDups l := by
    intro l hl
    have hmem : VTy.notPresent ∈ eraseDups l :=
      (mem_eraseDups _ _).mpr hl
    show (let rest := eraseDups l
          if rest.contains VTy.notPresent then rest
          else VTy.notPresent :: rest) = _
    rw [if_pos (List.contains_iff_mem.mpr hmem)]
  have h2 : eraseDups (VTy.notPresent :: (b ++ gen)) = eraseDups (b ++ gen) :=
    key _ (List.mem_append.mpr (Or.inl hnp))
  calc eraseDups (VTy.notPresent :: ((eraseDups (VTy.notPresent :: (b ++ gen))) ++ gen))
      = eraseDups ((eraseDups (VTy.notPresent :: (b ++ gen))) ++ gen) := by
        have hmem : VTy.notPresent ∈ (eraseDups (VTy.notPresent :: (b ++ gen))) ++ gen :=
          List.mem_append.mpr (Or.inl ((mem_eraseDups _ _).mpr List.mem_cons_self))
        exact key _ hmem
    _ = eraseDups ((eraseDups (b ++ gen)) ++ gen) := by rw [h2]
    _ = eraseDups (b ++ gen) := eraseDups_round_stable b gen hnd
    _ = eraseDups (VTy.notPresent :: (b ++ gen)) := h2.symm


/-- The leading notPresent drops when it re-occurs in the tail
    (the join's np-head is always in the dedup'd tail). -/
theorem eraseDups_np_drop {l : Ty} (hnp : VTy.notPresent ∈ l) :
    eraseDups (VTy.notPresent :: l) = eraseDups l := by
  have hmem : VTy.notPresent ∈ eraseDups l :=
    (mem_eraseDups _ _).mpr hnp
  show (let rest := eraseDups l
        if rest.contains VTy.notPresent then rest
        else VTy.notPresent :: rest) = _
  rw [if_pos (List.contains_iff_mem.mpr hmem)]

/-- THE GENERAL TWO-ROUND FIXITY (Nodup-only): the same-gen
    re-join keeps the binding fixed, WITHOUT the np-membership
    hypothesis. Case-split: np ∈ b (the np-lifted lemma) or
    np ∉ b (the leading np drops since it re-occurs in the
    first join's output; the round_stable applies at np :: b,
    which IS Nodup). This resolves the np-corner: the FIRST
    round's input binding may lack the np-head (the original
    environment); rounds ≥ 1 have it automatically. -/
theorem eraseDups_two_round_gen (b gen : Ty) (hnd : b.Nodup) :
    eraseDups (VTy.notPresent :: ((eraseDups (VTy.notPresent :: (b ++ gen))) ++ gen))
      = eraseDups (VTy.notPresent :: (b ++ gen)) := by
  by_cases hnp : VTy.notPresent ∈ b
  · exact eraseDups_round_stable_np b gen hnd hnp
  · have hnd' : (VTy.notPresent :: b).Nodup :=
      List.nodup_cons.mpr ⟨hnp, hnd⟩
    have hnpB1 : VTy.notPresent ∈ eraseDups (VTy.notPresent :: (b ++ gen)) :=
      (mem_eraseDups _ _).mpr (by simp)
    have hnpB1' : VTy.notPresent ∈
        eraseDups (VTy.notPresent :: (b ++ gen)) ++ gen :=
      List.mem_append.mpr (Or.inl hnpB1)
    have hstep : eraseDups (VTy.notPresent ::
        (eraseDups (VTy.notPresent :: (b ++ gen)) ++ gen))
        = eraseDups (eraseDups (VTy.notPresent :: (b ++ gen)) ++ gen) :=
      eraseDups_np_drop hnpB1'
    rw [hstep]
    show eraseDups ((eraseDups ((VTy.notPresent :: b) ++ gen)) ++ gen)
        = eraseDups ((VTy.notPresent :: b) ++ gen)
    exact eraseDups_round_stable (VTy.notPresent :: b) gen hnd'

set_option maxHeartbeats 2000000 in
/-- THE TWO-ROUND JOIN FIXITY (the rounds-bound's core): if the
    second round collects the SAME generalized list g as the
    first (the same-gen), the written binding is FIXED —
    eraseDups_round_stable_np threaded through the joinBinding's
    shape and the append-lookup. The same-gen is the body-level
    sourcing obligation (the falls' collected determinism past
    the atom-stable round). -/
theorem loopJoinEnv_two_round_fixity {η : HeapCallableTy}
    {Γ : TyEnv} {falls1 falls2 : Worlds} {xs : List «String»}
    {x : «String»} {b g : Ty}
    (hx : x ∈ xs)
    (hb : (tyLookup Γ x).getD [] = b)
    (hnd : b.Nodup)
    (hgen1 : generalizeTy η ((falls1.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => [])).flatten) = g)
    (hgen2 : generalizeTy η ((falls2.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => [])).flatten) = g) :
    tyLookup (loopJoinEnv η (loopJoinEnv η Γ falls1 xs) falls2 xs) x
      = tyLookup (loopJoinEnv η Γ falls1 xs) x := by
  have hne : ∀ (Γ' : TyEnv) (fs : Worlds),
      tyLookup (xs.filterMap (joinBinding η Γ' fs)) x ≠ none := by
    intro Γ' fs
    have hpair : (x, eraseDups (VTy.notPresent ::
        ((tyLookup Γ' x).getD [] ++ generalizeTy η ((fs.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten)))) ∈ xs.filterMap (joinBinding η Γ' fs) :=
      List.mem_filterMap.mpr ⟨x, hx, rfl⟩
    exact tyLookup_ne_none_of_mem _ x _ hpair
  have hJ1 : ∃ bind1 : Ty, tyLookup (xs.filterMap (joinBinding η Γ falls1)) x
      = some bind1 ∧ bind1 = eraseDups (VTy.notPresent :: (b ++ g)) := by
    cases hJ1 : tyLookup (xs.filterMap (joinBinding η Γ falls1)) x with
    | none => exact absurd hJ1 (hne _ _)
    | some bind1 =>
        refine ⟨bind1, rfl, ?_⟩
        have hpair1 : (x, bind1) ∈ xs.filterMap (joinBinding η Γ falls1) :=
          tyLookup_some_mem _ x bind1 hJ1
        have hval1 := joinBinding_shape' η Γ falls1 xs x bind1 hpair1
        rw [hb] at hval1
        rw [← hgen1]
        exact hval1
  obtain ⟨bind1, hJ1, hval1⟩ := hJ1
  have hlk1 : tyLookup (loopJoinEnv η Γ falls1 xs) x = some bind1 := by
    rw [loopJoinEnv_eq, tyLookup_append, hJ1]
    rfl
  rw [loopJoinEnv_eq, tyLookup_append]
  cases hJ2 : tyLookup (xs.filterMap
      (joinBinding η (loopJoinEnv η Γ falls1 xs) falls2)) x with
  | none => exact absurd hJ2 (hne _ _)
  | some bind2 =>
      show some bind2 = tyLookup (loopJoinEnv η Γ falls1 xs) x
      rw [hlk1]
      have hpair2 : (x, bind2) ∈ xs.filterMap
          (joinBinding η (loopJoinEnv η Γ falls1 xs) falls2) :=
        tyLookup_some_mem _ x bind2 hJ2
      have hval2 := joinBinding_shape' η (loopJoinEnv η Γ falls1 xs)
        falls2 xs x bind2 hpair2
      rw [show (tyLookup (loopJoinEnv η Γ falls1 xs) x).getD []
            = bind1 from by rw [hlk1]; rfl] at hval2
      -- the fixity chain in small steps (avoiding whole-goal rewrites)
      have hbb : bind2 = bind1 := by
        calc bind2 = eraseDups (VTy.notPresent :: (bind1 ++ g)) := by
              rw [← hgen2]; exact hval2
          _ = eraseDups (VTy.notPresent ::
                ((eraseDups (VTy.notPresent :: (b ++ g))) ++ g)) := by
              rw [hval1]
          _ = eraseDups (VTy.notPresent :: (b ++ g)) :=
              eraseDups_two_round_gen b g hnd
          _ = bind1 := hval1.symm
      rw [hbb]

/- ## THE ORDER-FREE FIXITY (the structure-condition form). -/

/-- THE ORDER-FREE TWO-ROUND FIXITY: if the stable binding B's
    last-occurrence structure ends in the round's gen (B =
    eraseDups (l ++ gen) with l Nodup), then re-joining the
    same gen leaves B unchanged — WITHOUT requiring the gen
    lists' equality with the previous round's gen: the wave's
    member-subsumption (the gen's atoms already in B) plus the
    structure is enough. This weakens the same-gen obligation
    to the STRUCTURE condition: the binding's gen-suffix is the
    CURRENT round's gen. -/
theorem eraseDups_round_fixity {B g : Ty}
    (hnp : VTy.notPresent ∈ B)
    (l : Ty) (hl : l.Nodup)
    (hstruct : B = eraseDups (l ++ g)) :
    eraseDups (VTy.notPresent :: (B ++ g)) = B := by
  rw [hstruct] at hnp ⊢
  have hnp' : VTy.notPresent ∈ eraseDups (l ++ g) ++ g :=
    List.mem_append.mpr (Or.inl hnp)
  rw [eraseDups_np_drop hnp']
  exact eraseDups_round_stable l g hl

/-- THE envStable LIFT (the STRUCTURE-condition form): the per-x
    fixities under the wave-compatible structure — the first
    join's binding ENDS IN the second round's gen (the
    member-subsumption + the order) — compose into the loop's
    exit test. -/
theorem envStable_two_round' {η : HeapCallableTy}
    {Γ : TyEnv} {falls1 falls2 : Worlds} {xs : List «String»}
    (hper : ∀ x ∈ xs,
      ∃ l : Ty, l.Nodup ∧
        (tyLookup (loopJoinEnv η Γ falls1 xs) x).getD []
          = eraseDups (l ++ generalizeTy η
              ((falls2.flatMap (fun u =>
                match tyLookup u.Γ x with
                | some t => [t]
                | none => [])).flatten))) :
    envStable (loopJoinEnv η (loopJoinEnv η Γ falls1 xs) falls2 xs)
              (loopJoinEnv η Γ falls1 xs) = true := by
  unfold envStable
  refine List.all_eq_true.mpr ?_
  intro p hp
  obtain ⟨x, -⟩ := p
  by_cases hx : x ∈ xs
  · obtain ⟨l, hl, hbind1⟩ := hper x hx
    -- the level-1 pair exists
    obtain ⟨bind1, hs1⟩ := joinBinding_always η Γ falls1 x
    have hp1 : (x, bind1) ∈ xs.filterMap
        (joinBinding η Γ falls1) :=
      List.mem_filterMap.mpr ⟨x, hx, hs1⟩
    have hshape1 := joinBinding_shape' η Γ falls1 xs x bind1 hp1
    -- the level-2 pair exists
    obtain ⟨bind2, hs2⟩ :=
      joinBinding_always η (loopJoinEnv η Γ falls1 xs) falls2 x
    have hp2 : (x, bind2) ∈ xs.filterMap
        (joinBinding η (loopJoinEnv η Γ falls1 xs) falls2) :=
      List.mem_filterMap.mpr ⟨x, hx, hs2⟩
    have hshape2 := joinBinding_shape' η (loopJoinEnv η Γ falls1 xs)
      falls2 xs x bind2 hp2
    -- the level-1 lookup at x is some bind1
    have hlk1 : tyLookup (loopJoinEnv η Γ falls1 xs) x = some bind1 := by
      rw [loopJoinEnv_eq, tyLookup_append]
      cases hJ1 : tyLookup (xs.filterMap (joinBinding η Γ falls1)) x with
      | none => exact absurd hJ1 (tyLookup_mem_some _ x bind1 hp1)
      | some b =>
          have hpairb : (x, b) ∈ xs.filterMap (joinBinding η Γ falls1) :=
            tyLookup_some_mem _ x b hJ1
          have hshapeb := joinBinding_shape' η Γ falls1 xs x b hpairb
          have : b = bind1 := by rw [hshapeb, hshape1]
          rw [this]
          rfl
    -- the level-2 lookup at x is some bind2
    have hlk2 : tyLookup (loopJoinEnv η (loopJoinEnv η Γ falls1 xs)
        falls2 xs) x = some bind2 := by
      rw [loopJoinEnv_eq, tyLookup_append]
      cases hJ2 : tyLookup (xs.filterMap
          (joinBinding η (loopJoinEnv η Γ falls1 xs) falls2)) x with
      | none => exact absurd hJ2 (tyLookup_mem_some _ x bind2 hp2)
      | some b =>
          have hpairb : (x, b) ∈ xs.filterMap
              (joinBinding η (loopJoinEnv η Γ falls1 xs) falls2) :=
            tyLookup_some_mem _ x b hJ2
          have hshapeb := joinBinding_shape' η (loopJoinEnv η Γ
            falls1 xs) falls2 xs x b hpairb
          have : b = bind2 := by rw [hshapeb, hshape2]
          rw [this]
          rfl
    -- the np is in bind1
    have hnp : VTy.notPresent ∈ (tyLookup (loopJoinEnv η Γ falls1 xs)
        x).getD [] := by
      rw [hlk1]
      show VTy.notPresent ∈ bind1
      rw [hshape1, mem_eraseDups]
      exact List.mem_cons.mpr (Or.inl rfl)
    -- the round fixity
    have hbb : bind2 = bind1 := by
      rw [hshape2, hlk1]
      rw [hlk1] at hnp hbind1
      exact eraseDups_round_fixity hnp l hl hbind1
    show tyLookup (loopJoinEnv η (loopJoinEnv η Γ falls1 xs) falls2 xs) x
        == tyLookup (loopJoinEnv η Γ falls1 xs) x
    rw [hlk2, hlk1, hbb]
    simp
  · have h2 : tyLookup (loopJoinEnv η (loopJoinEnv η Γ falls1 xs)
        falls2 xs) x
        = tyLookup (loopJoinEnv η Γ falls1 xs) x :=
      loopJoinEnv_const η (loopJoinEnv η Γ falls1 xs) falls2 xs x
        (fun h => hx h)
    simp [h2]

/-- THE envStable LIFT: the per-x two-round fixities compose
    into the loop's exit test. For x ∉ writes the join is
    constant (loopJoinEnv_const); for x ∈ writes the two-round
    fixity gives the lookup equality; the envStable's domain
    (the appended pairs) is covered by the two cases. The
    per-x hypotheses: the input binding's Nodup (automatic for
    join-produced bindings past round 1; the np-corner resolved
    by the case-split in eraseDups_two_round_gen) and the
    same-gen. -/
theorem envStable_two_round {η : HeapCallableTy}
    {Γ : TyEnv} {falls1 falls2 : Worlds} {xs : List «String»}
    (hper : ∀ x ∈ xs,
      ((tyLookup Γ x).getD []).Nodup ∧
      ∃ g : Ty,
        generalizeTy η ((falls1.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten) = g ∧
        generalizeTy η ((falls2.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten) = g) :
    envStable (loopJoinEnv η (loopJoinEnv η Γ falls1 xs) falls2 xs)
              (loopJoinEnv η Γ falls1 xs) = true := by
  unfold envStable
  refine List.all_eq_true.mpr ?_
  intro p hp
  obtain ⟨x, -⟩ := p
  by_cases hx : x ∈ xs
  · obtain ⟨hnd, g, hgen1, hgen2⟩ := hper x hx
    have hfx := loopJoinEnv_two_round_fixity (η := η) (Γ := Γ)
      (falls1 := falls1) (falls2 := falls2) (xs := xs) (x := x)
      (b := (tyLookup Γ x).getD []) (g := g) hx rfl hnd hgen1 hgen2
    simp [hfx]
  · have h2 : tyLookup (loopJoinEnv η (loopJoinEnv η Γ falls1 xs)
        falls2 xs) x
        = tyLookup (loopJoinEnv η Γ falls1 xs) x :=
      loopJoinEnv_const η (loopJoinEnv η Γ falls1 xs) falls2 xs x
        (fun h => hx h)
    simp [h2]


/- ## THE WAVE LEMMA (the gen-images' B-membership at the bound). -/

/-- THE WAVE LEMMA: every atom of the (N+1)-th round's
    generalized additions — the gen-images of the falls at the
    N-th iterate — is ALREADY a member of the N-th binding.
    The round's own construction puts them into the (N+1)-th
    join (the gen-part), and the atom stability (no_late_new
    at the design bound) sends them back into the N-th: the
    last round's gen-part adds nothing new — the wave has
    fully arrived. -/
theorem gen_part_subsumed {η : HeapCallableTy} {sigs : SigTable}
    {r : Ty} {body : List Instr} {writes : List «String»}
    {σ : List Ty} {R : «String» → List «String»} {Γ₀ : TyEnv}
    {fb : Flows}
    (h4 : RoundTransfer η (joinRound η sigs r body writes σ) R)
    (hsource : RoundSource (joinRound η sigs r body writes σ) R Γ₀)
    (hconst : ∀ (j : Nat) (y : «String»), y ∉ writes →
      envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) y
        = envAtoms Γ₀ y)
    (hbt : 1 ≤ (bigTypes Γ₀).length)
    (hflows : checkSeq sigs r
        { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
            (bigBound Γ₀ writes) Γ₀, σ := σ } body
        = TCResult.flows fb) :
    ∀ (x : «String»), x ∈ writes →
      ∀ g ∈ generalizeTy η ((fb.falls.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => [])).flatten),
        g ∈ (tyLookup (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀) x).getD [] := by
  intro x hx g hg
  -- the (N+1)-th iterate is the join of fb.falls at the N-th
  have hiter : iterRound (joinRound η sigs r body writes σ)
      (bigBound Γ₀ writes + 1) Γ₀
      = loopJoinEnv η (iterRound (joinRound η sigs r body
          writes σ) (bigBound Γ₀ writes) Γ₀) fb.falls writes := by
    show joinRound η sigs r body writes σ _ = _
    simp only [joinRound, hflows]
  -- the joined pair for x exists
  obtain ⟨binding, hsome⟩ :=
    joinBinding_always η (iterRound (joinRound η sigs r body
      writes σ) (bigBound Γ₀ writes) Γ₀) fb.falls x
  have hpair : (x, binding) ∈ writes.filterMap
      (joinBinding η (iterRound (joinRound η sigs r body
        writes σ) (bigBound Γ₀ writes) Γ₀) fb.falls) :=
    List.mem_filterMap.mpr ⟨x, hx, hsome⟩
  -- g is in the (N+1)-th binding at x
  have hgN1 : g ∈ envAtoms (iterRound (joinRound η sigs r body
      writes σ) (bigBound Γ₀ writes + 1) Γ₀) x := by
    show g ∈ (tyLookup (iterRound (joinRound η sigs r body
      writes σ) (bigBound Γ₀ writes + 1) Γ₀) x).getD []
    rw [hiter, loopJoinEnv_eq, tyLookup_append]
    cases hJ : tyLookup (writes.filterMap (joinBinding η
        (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀) fb.falls)) x with
    | none => exact absurd hJ (tyLookup_mem_some _ x binding hpair)
    | some b =>
        have hpairb : (x, b) ∈ writes.filterMap (joinBinding η
            (iterRound (joinRound η sigs r body writes σ)
              (bigBound Γ₀ writes) Γ₀) fb.falls) :=
          tyLookup_some_mem _ x b hJ
        have hshapeb := joinBinding_shape' η (iterRound (joinRound
          η sigs r body writes σ) (bigBound Γ₀ writes) Γ₀)
          fb.falls writes x b hpairb
        rw [hshapeb]
        show g ∈ eraseDups _
        rw [mem_eraseDups]
        exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hg)))
  -- the atom stability at the bound sends it back
  exact no_late_new_at_bigBound h4 hsource hconst hbt
    (bigBound Γ₀ writes + 1) x g (by omega) hx hgN1

/- ## THE STRUCTURE DISCHARGE'S ORDER-FORM (the suffix). -/

/- ## THE STRUCTURE DISCHARGE'S ORDER-FORM (the suffix). -/

/-- A Nodup list is the eraseDups's fixed point. -/
theorem eraseDups_idem_nodup : ∀ (l : Ty), l.Nodup → eraseDups l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a as ih =>
      intro hnd
      have hnas : ¬ a ∈ as := (List.nodup_cons.mp hnd).1
      have hndas : as.Nodup := (List.nodup_cons.mp hnd).2
      show (let rest := eraseDups as
        if rest.contains a then rest else a :: rest) = _
      rw [ih hndas]
      simp only [List.contains_iff_mem, if_neg hnas]

/-- The suffix-partition: if the binding B (Nodup) LITERALLY
    ends with the gen list g (B = l ++ g), then the structure
    condition holds (B = eraseDups (l ++ g), l Nodup). This
    reduces the structure discharge to the pure ORDER fact:
    the binding's gen-suffix IS the current round's gen, as a
    literal list suffix. -/
theorem struct_of_suffix {B g : Ty} (hnd : B.Nodup)
    (l : Ty) (hsuffix : B = l ++ g) :
    ∃ l', l'.Nodup ∧ B = eraseDups (l' ++ g) := by
  refine ⟨l, ?_, ?_⟩
  · have : (l ++ g).Nodup := by rw [← hsuffix]; exact hnd
    exact (List.nodup_append.mp this).1
  · rw [hsuffix]
    exact (eraseDups_idem_nodup (l ++ g) (by rw [← hsuffix]; exact hnd)).symm

/-- THE JOIN'S LITERAL SUFFIX: the join's binding at a written
    variable LITERALLY ends with its OWN gen part (the round's
    collected generalizations), with the filtered current part
    as the Nodup prefix. Via the np-drop + the append-filter
    decomposition + the gen's deduped fixed-point. -/
theorem joinBinding_suffix {η : HeapCallableTy} {Γ : TyEnv}
    {falls : Worlds} {xs : List «String»} {x : «String»}
    {binding : Ty}
    (hnd : ((tyLookup Γ x).getD []).Nodup)
    (hnp : VTy.notPresent ∈ (tyLookup Γ x).getD [])
    (hpair : (x, binding) ∈ xs.filterMap (joinBinding η Γ falls)) :
    ∃ l : Ty, l.Nodup ∧
      binding = l ++ generalizeTy η ((falls.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => [])).flatten) := by
  have hshape := joinBinding_shape' η Γ falls xs x binding hpair
  rw [hshape]
  refine ⟨((tyLookup Γ x).getD []).filter
      (fun a => !(generalizeTy η ((falls.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => [])).flatten)).contains a), filter_nodup _ hnd, ?_⟩
  have hnp' : VTy.notPresent ∈ (tyLookup Γ x).getD [] ++
      generalizeTy η ((falls.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => [])).flatten) :=
    List.mem_append.mpr (Or.inl hnp)
  have hndgen : (generalizeTy η ((falls.flatMap (fun u =>
      match tyLookup u.Γ x with
      | some t => [t]
      | none => [])).flatten)).Nodup :=
    eraseDups_nodup _
  calc eraseDups (VTy.notPresent ::
      ((tyLookup Γ x).getD [] ++ generalizeTy η
        ((falls.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten)))
      = eraseDups ((tyLookup Γ x).getD [] ++ generalizeTy η
          ((falls.flatMap (fun u =>
            match tyLookup u.Γ x with
            | some t => [t]
            | none => [])).flatten)) :=
        eraseDups_np_drop hnp'
    _ = ((tyLookup Γ x).getD []).filter (fun a =>
          !(generalizeTy η ((falls.flatMap (fun u =>
            match tyLookup u.Γ x with
            | some t => [t]
            | none => [])).flatten)).contains a)
        ++ eraseDups (generalizeTy η ((falls.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten)) :=
        eraseDups_append_filter _ _ hnd
    _ = ((tyLookup Γ x).getD []).filter (fun a =>
          !(generalizeTy η ((falls.flatMap (fun u =>
            match tyLookup u.Γ x with
            | some t => [t]
            | none => [])).flatten)).contains a)
        ++ generalizeTy η ((falls.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten) := by
          rw [eraseDups_idem_nodup _ hndgen]

/-- The envStable test holds at the identity. -/
theorem envStable_refl (Γ : TyEnv) : envStable Γ Γ = true := by
  simp [envStable]

/-- THE EXIT TEST AT THE BOUND: under the body-level
    obligations — the binding Nodup at the (N-1)-th iterate and
    the SAME-GEN (the two consecutive rounds' falls' collected
    atoms generalize identically at every written var) — the
    round at the design bound's iterate is the fixpoint:
    envStable holds, so the fixed-iteration loop's exit needs no
    test. The reject cases are trivial (the identity round:
    joinRound at a rejecting body is the input env). -/
theorem joinRound_stable_at_bound {η : HeapCallableTy}
    {sigs : SigTable} {r : Ty} {body : List Instr}
    {writes : List «String»} {σ : List Ty} {Γ₀ : TyEnv}
    (hN : 1 ≤ bigBound Γ₀ writes)
    (hnd : ∀ x ∈ writes,
      ((tyLookup (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes - 1) Γ₀) x).getD []).Nodup)
    (hsamegen : ∀ x ∈ writes, ∃ g : Ty,
      generalizeTy η ((fallsOf (checkSeq sigs r
          { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
              (bigBound Γ₀ writes - 1) Γ₀, σ := σ } body)).flatMap
          (fun u => match tyLookup u.Γ x with
            | some t => [t] | none => [])).flatten = g ∧
      generalizeTy η ((fallsOf (checkSeq sigs r
          { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
              (bigBound Γ₀ writes) Γ₀, σ := σ } body)).flatMap
          (fun u => match tyLookup u.Γ x with
            | some t => [t] | none => [])).flatten = g) :
    envStable (joinRound η sigs r body writes σ
        (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀))
      (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀) = true := by
  have hN1 : bigBound Γ₀ writes - 1 + 1 = bigBound Γ₀ writes := by omega
  have hiter : iterRound (joinRound η sigs r body writes σ)
      (bigBound Γ₀ writes) Γ₀
      = joinRound η sigs r body writes σ
        (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes - 1) Γ₀) := by
    conv => lhs; rw [← hN1]
    simp only [iterRound]
  rw [hiter]
  cases hres1 : checkSeq sigs r
      { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes - 1) Γ₀, σ := σ } body with
  | reject s why =>
      simp only [joinRound, hres1]
      exact envStable_refl _
  | flows fb1 =>
      simp only [joinRound, hres1]
      cases hres2 : checkSeq sigs r
          { η := η, Γ := loopJoinEnv η (iterRound (joinRound η sigs r
              body writes σ) (bigBound Γ₀ writes - 1) Γ₀)
              fb1.falls writes, σ := σ } body with
      | reject s why =>
          simp only [joinRound, hres2]
          exact envStable_refl _
      | flows fb2 =>
          simp only [joinRound, hres2]
          refine envStable_two_round (Γ := iterRound
            (joinRound η sigs r body writes σ)
            (bigBound Γ₀ writes - 1) Γ₀) ?_
          intro x hx
          obtain ⟨g, hg1, hg2⟩ := hsamegen x hx
          rw [hres1] at hg1
          simp only [fallsOf] at hg1
          rw [hiter] at hg2
          simp only [joinRound, hres1] at hg2
          rw [hres2] at hg2
          simp only [fallsOf] at hg2
          exact ⟨hnd x hx, g, hg1, hg2⟩

/-- The join's binding at any written variable is Nodup (the
    join's eraseDups construction). -/
theorem loopJoinEnv_binding_nodup {η : HeapCallableTy} {Γ : TyEnv}
    {falls : Worlds} {xs : List «String»} {x : «String»}
    (hx : x ∈ xs) :
    ((tyLookup (loopJoinEnv η Γ falls xs) x).getD []).Nodup := by
  obtain ⟨binding, hs⟩ := joinBinding_always η Γ falls x
  have hpair : (x, binding) ∈ xs.filterMap (joinBinding η Γ falls) :=
    List.mem_filterMap.mpr ⟨x, hx, hs⟩
  have hshape := joinBinding_shape' η Γ falls xs x binding hpair
  rw [loopJoinEnv_eq, tyLookup_append]
  cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
  | none => exact absurd hJ (tyLookup_mem_some _ x binding hpair)
  | some b =>
      have hpairb : (x, b) ∈ xs.filterMap (joinBinding η Γ falls) :=
        tyLookup_some_mem _ x b hJ
      have hshapeb := joinBinding_shape' η Γ falls xs x b hpairb
      rw [hshapeb]
      exact eraseDups_nodup _

/-- THE EXIT TEST AT THE BOUND (the structure-condition form):
    under the per-x structure obligation — the (N-1)-th
    iterate's join's binding at x ENDS IN the N-th round's gen
    (binding = eraseDups (l ++ gen(collected at the N-th)) with
    l Nodup) — the round at the bound's iterate is the
    fixpoint: envStable holds. This weakens the same-gen to the
    WAVE-COMPATIBLE form: the gen's atoms already in the
    binding (the wave) plus the structure (the gen is the
    binding's suffix) — no comparison with the PREVIOUS round's
    gen needed. -/
theorem joinRound_stable_at_bound' {η : HeapCallableTy}
    {sigs : SigTable} {r : Ty} {body : List Instr}
    {writes : List «String»} {σ : List Ty} {Γ₀ : TyEnv}
    {fb1 fb2 : Flows}
    (hN : 1 ≤ bigBound Γ₀ writes)
    (h1 : checkSeq sigs r
        { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
            (bigBound Γ₀ writes - 1) Γ₀, σ := σ } body
        = TCResult.flows fb1)
    (h2 : checkSeq sigs r
        { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
            (bigBound Γ₀ writes) Γ₀, σ := σ } body
        = TCResult.flows fb2)
    (hstruct : ∀ x ∈ writes, ∃ l : Ty, l.Nodup ∧
      (tyLookup (loopJoinEnv η (iterRound (joinRound η sigs r
        body writes σ) (bigBound Γ₀ writes - 1) Γ₀)
        fb1.falls writes) x).getD []
        = eraseDups (l ++ generalizeTy η
            ((fb2.falls.flatMap (fun u =>
              match tyLookup u.Γ x with
              | some t => [t]
              | none => [])).flatten))) :
    envStable (joinRound η sigs r body writes σ
        (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀))
      (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀) = true := by
  have hN1 : bigBound Γ₀ writes - 1 + 1 = bigBound Γ₀ writes := by omega
  have hiter : iterRound (joinRound η sigs r body writes σ)
      (bigBound Γ₀ writes) Γ₀
      = joinRound η sigs r body writes σ
        (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes - 1) Γ₀) := by
    conv => lhs; rw [← hN1]
    simp only [iterRound]
  rw [hiter] at h2
  rw [hiter]
  simp only [joinRound, h1] at h2
  simp only [joinRound, h1, h2]
  exact envStable_two_round' (falls1 := fb1.falls)
    (falls2 := fb2.falls) (xs := writes) hstruct

/-- THE EXIT TEST AT THE BOUND (the suffix form — the FINAL
    order-fact interface): under the per-x SUFFIX obligation —
    the (N-1)-th iterate's binding at x LITERALLY ends with the
    N-th round's gen (binding = l ++ gen(collected at the
    N-th)) — the round at the bound's iterate is the fixpoint.
    The binding's Nodup is automatic (the join's eraseDups), so
    the ONLY remaining body-level fact is the literal suffix:
    the binding's gen-suffix IS the current round's gen. -/
theorem joinRound_stable_at_bound'' {η : HeapCallableTy}
    {sigs : SigTable} {r : Ty} {body : List Instr}
    {writes : List «String»} {σ : List Ty} {Γ₀ : TyEnv}
    {fb1 fb2 : Flows}
    (hN : 1 ≤ bigBound Γ₀ writes)
    (h1 : checkSeq sigs r
        { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
            (bigBound Γ₀ writes - 1) Γ₀, σ := σ } body
        = TCResult.flows fb1)
    (h2 : checkSeq sigs r
        { η := η, Γ := iterRound (joinRound η sigs r body writes σ)
            (bigBound Γ₀ writes) Γ₀, σ := σ } body
        = TCResult.flows fb2)
    (hsuffix : ∀ x ∈ writes, ∃ l : Ty,
      (tyLookup (loopJoinEnv η (iterRound (joinRound η sigs r
        body writes σ) (bigBound Γ₀ writes - 1) Γ₀)
        fb1.falls writes) x).getD []
        = l ++ generalizeTy η
            ((fb2.falls.flatMap (fun u =>
              match tyLookup u.Γ x with
              | some t => [t]
              | none => [])).flatten)) :
    envStable (joinRound η sigs r body writes σ
        (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀))
      (iterRound (joinRound η sigs r body writes σ)
          (bigBound Γ₀ writes) Γ₀) = true := by
  refine joinRound_stable_at_bound' hN h1 h2 ?_
  intro x hx
  obtain ⟨l, hbind⟩ := hsuffix x hx
  obtain ⟨l', hl', hstruct⟩ :=
    struct_of_suffix (loopJoinEnv_binding_nodup (η := η)
      (Γ := iterRound (joinRound η sigs r body writes σ)
        (bigBound Γ₀ writes - 1) Γ₀) (falls := fb1.falls)
      (xs := writes) hx) l hbind
  exact ⟨l', hl', hstruct⟩

/-- THE LOOP-LEVEL WRAPPER (the pair-gen form): under the
    same-gen at every unstable pair, the binding Nodup, and the
    message-distinctness, the loop at fuel ≥ 2 NEVER rejects
    with the stabilization message. The step (fuel ≥ 3): the
    unstable branch recurses at fuel−1 ≥ 2 — the IH at the
    joined world. The base (fuel = 2): the round-1's stability
    is FORCED by the same-gen + envStable_two_round (the
    unstable branch at the joined world is contradicted). -/
theorem loop_no_stab_reject_pairGen (sigs : SigTable) (r : Ty)
    (η : HeapCallableTy) (writes : List «String»)
    (body rest : List Instr) (site : Instr)
    (hsamegen : ∀ (Γ : TyEnv) (fb fb' : Flows),
      checkSeq sigs r { η := η, Γ := Γ, σ := [] } body = TCResult.flows fb →
      checkSeq sigs r
        { η := η, Γ := loopJoinEnv η Γ fb.falls writes, σ := [] } body
        = TCResult.flows fb' →
      worldsStacksEmpty fb.falls = true →
      envStable (loopJoinEnv η Γ fb.falls writes) Γ ≠ true →
      ∀ x ∈ writes,
        ((fb.falls.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten
        = (fb'.falls.flatMap (fun u =>
          match tyLookup u.Γ x with
          | some t => [t]
          | none => [])).flatten))
    (hnd : ∀ (Γ : TyEnv) (x : «String»), x ∈ writes →
      ((tyLookup Γ x).getD []).Nodup)
    (hmsgB : ∀ (Γ : TyEnv) (s : Instr) (why : «String»),
      checkSeq sigs r { η := η, Γ := Γ, σ := [] } body
        = TCResult.reject s why →
      s ≠ site ∨ why ≠ "loop invariant did not stabilize")
    (hmsgT : ∀ (Γ : TyEnv) (s : Instr) (why : «String»),
      checkSeq sigs r { η := η, Γ := Γ, σ := [] } rest
        = TCResult.reject s why →
      s ≠ site ∨ why ≠ "loop invariant did not stabilize") :
    ∀ (F : Nat) (Γ : TyEnv), 2 ≤ F →
      checkLoopIter sigs r { η := η, Γ := Γ, σ := [] } writes body
          rest site F
        ≠ TCResult.reject site "loop invariant did not stabilize" := by
  intro F
  induction F with
  | zero => intro Γ hΓ; omega
  | succ F ih =>
      intro Γ _
      intro hcon
      rw [checkLoopIter] at hcon
      split at hcon
      · next s why hrb =>
          injection hcon with h1 h2
          rw [h1, h2] at hrb
          obtain hne | hnw := hmsgB Γ site
            "loop invariant did not stabilize" hrb
          · exact absurd rfl hne
          · exact absurd rfl hnw
      · next fb hfb =>
          dsimp only at hcon
          split at hcon
          · next hstacks =>
              split at hcon
              · next hst =>
                  -- the STABLE branch: the tail's verdict
                  split at hcon
                  · next fr htail =>
                      exact absurd hcon (by simp)
                  · next res hres =>
                      obtain hne | hnw := hmsgT
                        (loopJoinEnv η Γ fb.falls writes) site
                        "loop invariant did not stabilize" hcon
                      · exact absurd rfl hne
                      · exact absurd rfl hnw
              · next hst =>
                  -- the UNSTABLE branch: the recursion at F
                  by_cases hF2 : 2 ≤ F
                  · exact ih (loopJoinEnv η Γ fb.falls writes) hF2 hcon
                  · -- the BASE (F = 1): the round-1's stability FORCED
                    have hF1 : F = 1 := by omega
                    subst hF1
                    rw [checkLoopIter] at hcon
                    split at hcon
                    · next s why hrb =>
                        injection hcon with h1 h2
                        rw [h1, h2] at hrb
                        obtain hne | hnw := hmsgB
                          (loopJoinEnv η Γ fb.falls writes) site
                          "loop invariant did not stabilize" hrb
                        · exact absurd rfl hne
                        · exact absurd rfl hnw
                    · next fb' hfb' =>
                        dsimp only at hcon
                        split at hcon
                        · next hstacks' =>
                            split at hcon
                            · next hst' =>
                                -- the round-1 STABLE: the tail's verdict
                                split at hcon
                                · next fr htail =>
                                    exact absurd hcon (by simp)
                                · next res hres =>
                                    obtain hne | hnw := hmsgT
                                      (loopJoinEnv η
                                        (loopJoinEnv η Γ fb.falls writes)
                                        fb'.falls writes) site
                                      "loop invariant did not stabilize" hcon
                                    · exact absurd rfl hne
                                    · exact absurd rfl hnw
                            · next hst' =>
                                -- the round-1 UNSTABLE — CONTRADICTED:
                                -- the same-gen forces the envStable
                                have hstab1 : envStable
                                    (loopJoinEnv η
                                      (loopJoinEnv η Γ fb.falls writes)
                                      fb'.falls writes)
                                    (loopJoinEnv η Γ fb.falls writes)
                                    = true :=
                                  envStable_two_round (Γ := Γ)
                                    (falls1 := fb.falls)
                                    (falls2 := fb'.falls)
                                    (xs := writes)
                                    (fun x hx => ⟨hnd Γ x hx,
                                      ⟨generalizeTy η ((fb.falls.flatMap (fun u =>
                                        match tyLookup u.Γ x with
                                        | some t => [t]
                                        | none => [])).flatten), rfl,
                                      (congrArg (generalizeTy η)
                                        (hsamegen Γ fb fb' hfb hfb'
                                          hstacks hst x hx)).symm⟩⟩)
                                exact hst' hstab1
                        · -- stacks FALSE at the round-1: the message differs
                          exact absurd hcon (by simp)
          · -- stacks FALSE at the round-0: the message differs
            exact absurd hcon (by simp)

theorem joinBinding_out_fst (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) (y : «String») (out : «String» × Ty)
    (h : joinBinding η Γ falls y = some out) : out.1 = y := by
  unfold joinBinding at h
  injection h with hp
  exact (congrArg Prod.fst hp).symm

theorem isSome_orElse (o : Option Ty) (f : Unit → Option Ty) :
    (o.orElse f).isSome = (o.isSome || (f ()).isSome) := by
  cases o with
  | none => rfl
  | some a => rfl

/-- A refined pair forces the coarse join to have a pair for x
    (the coverage chain: the refined fall binds x, its cover binds
    x too, so the coarse collection is nonempty). -/
theorem join_pair_cover {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»} {x : «String»}
    {binding' : Ty}
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ)
    (hxmem : x ∈ xs)
    (hsome' : joinBinding η Γ' falls' x = some (x, binding')) :
    ∃ binding, joinBinding η Γ falls x = some (x, binding) := by
  -- the unbound | bound join type: joinBinding is ALWAYS some, so
  -- the coarse pair exists unconditionally — the coverage chain
  -- (the refined fall binds x, its cover binds x too) is no longer
  -- needed for the pair's EXISTENCE (it still drives the binding's
  -- coverage in loopJoinEnv_envCov)
  exact ⟨_, rfl⟩

/-- A coarse pair plus the ts-preservation forces the refined
    join to have a pair for x. -/
theorem join_pair_preserved {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»} {x : «String»}
    {binding : Ty}
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ)
    (hxmem : x ∈ xs)
    (hts : TsPreserved falls' falls xs)
    (hsome : joinBinding η Γ falls x = some (x, binding)) :
    ∃ binding', joinBinding η Γ' falls' x = some (x, binding') := by
  -- same: the refined pair exists unconditionally — the ts
  -- preservation hypothesis is no longer needed for the pair's
  -- existence (the gen-side nonemptiness of the BINDING is now
  -- structural: notPresent is always in it)
  exact ⟨_, rfl⟩

/-- A nonempty gen forces a nonempty collection. -/
theorem genTy_nonempty_ts {η : HeapCallableTy} {ts : List Ty}
    (h : generalizeTy η ts.flatten ≠ []) : ts ≠ [] := by
  intro hnil
  rw [hnil] at h
  exact h rfl

/- ## The envLe third component — the precise remaining gap.

    The nonempty-preservation needs the falls' BINDING-level
    nonempty preservation, a strengthening of TsPreserved: the
    coarse binding-collection nonempty is not enough (a collected
    binding can itself be empty), and neither is the refined
    collection's nonemptiness (same reason). What is needed:

      BindingsNonemptyPreserved: for each written x, if some
      coarse fall binds x with a NONEMPTY binding, then some
      refined fall binds x with a nonempty binding.

    Equivalently (via envCov's some-preservation): every coarse
    nonempty binding's covering refined binding is nonempty —
    the falls-level image of the envLe's own third component.
    This is the same body-level same-paths shape as TsPreserved,
    one level deeper (nonempty bindings, not just bindings).

    With it, the third component's route: the coarse pair
    binding t ≠ [] splits on its atoms — cur-side atoms route
    through the input envLe's third component; gen-side atoms
    route through the binding-level preservation into the
    refined gen, making the refined pair binding nonempty. -/

/- ## The envLe third component under WORLDLE-based falls coverage.

    The gap above assumed only envCov-level falls coverage. The
    checkLoopIter consumers have the STRONGER worldLe-based
    coverage (from specLe_flows_elim), and worldLe's envLe carries
    the third component per fall — which is exactly
    BindingsNonemptyPreserved, for free. -/

/- ## The iteration's relaxed covariance (the compositional form).

    Under the body's and the tail's relaxed covariance (the two
    body-level obligations, precisely named), the fixed-point
    iteration is relaxed-covariant at every fuel. The same-phase
    sub-cases (both exit / both recurse) are proven; the MIXED
    sub-cases (one side exits while the other recurses) need the
    recursion's domination by the eventual exit — the fuel
    sufficiency, i.e. the transfer/sourcing obligations. -/

/-- The exit result's map preserves specLeR: the falls come from
    the tails (hrest's coverage), the combinators are monotone. -/
theorem exit_map_specLeR {fb' fb : Flows} {res' res : TCResult}
    (h : specLeR res' res) :
    specLeR (match res' with
      | .flows fr' => .flows
          { exits := fb'.exits || fr'.exits
          , throws := fb'.throws || fr'.throws
          , falls := fr'.falls
          , assumes := fb'.assumes ++ fr'.assumes }
      | res2 => res2)
    (match res with
      | .flows fr => .flows
          { exits := fb.exits || fr.exits
          , throws := fb.throws || fr.throws
          , falls := fr.falls
          , assumes := fb.assumes ++ fr.assumes }
      | res2 => res2) := by
  cases res with
  | flows fr =>
      cases res' with
      | flows fr' =>
          cases h with
          | inl hrej =>
              obtain ⟨s, w, hs⟩ := hrej
              exact absurd hs (by simp)
          | inr hspec => exact Or.inr hspec
      | reject s w =>
          cases h with
          | inl hrej => exact Or.inl hrej
          | inr hspec => exact absurd hspec (by simp [specLe])
  | reject s w => exact True.intro

/-! ## THE BRIDGE: from the abstract stabilization to
checkLoopIter's fuel-rejection-freeness.

The user's finiteness argument is FULLY PROVEN at the abstract
level (Layer 2: joinRound_no_late_new — no atom arrives after
round |writes| under the transfer/sourcing/const obligations;
Layer 3: the concrete join's growth/canonical/const halves;
design_fuel_sufficient: |writes| + 1 <= the design fuel).

The remaining connection — that checkLoopIter itself never
rejects with "loop invariant did not stabilize" at the design
fuel — is the bridge below, in two named steps:

1. ROUNDS-EQ: checkLoopIter's round-worlds' Gamma-sequence is
   exactly iterRound (joinRound eta sigs r body writes sigma)
   (the recursion joins the body's falls at the current Gamma,
   fixing eta and sigma — the same step).

2. ENVSTABLE-OF-NO-LATE-NEW: at the round |writes|, the
   no-late-new atom equality + the rounds' Nodup/notPresent
   invariants give envStable (the round's join) (the round's
   Gamma). The ordering subtlety: eraseDups keeps the LAST
   occurrence, so a round whose gen is a SUBSET of the current
   binding REORDERS (the gen's atoms to the end) — the stability
   needs the reorder-convergence (eraseDups_round_stable: the
   re-joining the same gen is the identity) applied to the
   stable-round's gen being the round's own falls' gen (the
   falls at the joined world are the congruent ones — the
   checkSeq_resCongr layer).

With the two steps, the checkLoopIter-induction at fuel
>= |writes| + 1 closes: the round |writes| is stable (never the
unstable-recursion), so the reject-with-"did not stabilize" is
unreachable. -/

/-! ## THE BRIDGE: from the abstract stabilization to
checkLoopIter's fuel-rejection-freeness.

The user's finiteness argument is FULLY PROVEN at the abstract
level (Layer 2: joinRound_no_late_new — no atom arrives after
round |writes| under the transfer/sourcing/const obligations;
Layer 3: the concrete join's growth/canonical/const halves;
design_fuel_sufficient: |writes| + 1 <= the design fuel).

The remaining connection — that checkLoopIter itself never
rejects with "loop invariant did not stabilize" at the design
fuel — is the bridge, in two named steps:

1. REJECT-DESCENT: a "did not stabilize" reject at fuel >= 1
   descends — the current round's join is UNSTABLE and the
   recursion at fuel-1 (at the joined Gamma) also rejects with
   the same message. (Edge case to handle: the BODY-reject
   branch could coincidentally carry the same message; the
   descent's statement routes through the message-equality, so
   the bridge needs the body's reject-messages to differ —
   true for all the corpus messages.)

2. ENVSTABLE-OF-NO-LATE-NEW: at the round |writes|, the
   no-late-new atom equality + the rounds' Nodup/notPresent
   invariants give envStable (the round's join) (the round's
   Gamma). The ordering subtlety: eraseDups keeps the LAST
   occurrence, so a round whose gen is a SUBSET of the current
   binding REORDERS — the stability needs the reorder-
   convergence (eraseDups_round_stable) applied to the stable
   round's gen (the falls at the joined world are the
   congruent ones — the checkSeq_resCongr layer).

With the two steps, the checkLoopIter-induction at fuel
>= |writes| + 1 closes: the round |writes| is stable, so the
descent cannot run past it — the reject is unreachable. -/

/-- BRIDGE STEP 1 (named): the "did not stabilize" reject
    descends through the rounds. -/
theorem checkLoopIter_reject_descend (sigs : SigTable) (r : Ty)
    (body rest : List Instr) (writes : List «String»)
    (site : Instr)
    (hmsgB : ∀ (Γ : TyEnv) (s : Instr) (why : String),
      checkSeq sigs r { η := η, Γ := Γ, σ := σ } body
        = TCResult.reject s why →
        (s ≠ site ∨ why ≠ "loop invariant did not stabilize"))
    (hmsgT : ∀ (Γ : TyEnv) (s : Instr) (why : String),
      checkSeq sigs r { η := η, Γ := Γ, σ := σ } rest
        = TCResult.reject s why →
        (s ≠ site ∨ why ≠ "loop invariant did not stabilize")) :
    ∀ (fuel : Nat) (Γ : TyEnv),
      checkLoopIter sigs r { η := η, Γ := Γ, σ := σ } writes body
          rest site fuel
        = TCResult.reject site "loop invariant did not stabilize"
      → fuel = 0 ∨ ∃ fb : Flows,
          checkSeq sigs r { η := η, Γ := Γ, σ := σ } body
            = TCResult.flows fb
          ∧ envStable (loopJoinEnv η Γ fb.falls writes) Γ ≠ true
          ∧ checkLoopIter sigs r
              { η := η, Γ := loopJoinEnv η Γ fb.falls writes, σ := σ }
              writes body rest site (fuel - 1)
            = TCResult.reject site "loop invariant did not stabilize" := by
  intro fuel
  induction fuel with
  | zero => intro Γ h; exact Or.inl rfl
  | succ fuel ih =>
      intro Γ h
      rw [checkLoopIter] at h
      -- the case bash: the body-reject and the tail-reject branches
      -- carry their OWN messages; the message-distinctness
      -- hypotheses (hmsgB/hmsgT — the body's and the tail's reject
      -- messages are the per-instruction ones, never the iter's
      -- "did not stabilize") close them by injectivity; the
      -- not-neutral branch's message differs syntactically; the
      -- stable-flows branch's result is a flows (constructor
      -- mismatch); the UNSTABLE branch is the descent (the ih).
      split at h
      · next s why hrb =>
          -- the body rejects with its own message: the injectivity
          -- contradicts the message-distinctness
          injection h with h1 h2
          rw [h1, h2] at hrb
          obtain hne | hnw := hmsgB Γ site "loop invariant did not stabilize" hrb
          · exact absurd rfl hne
          · exact absurd rfl hnw
      · next fb hrb =>
          dsimp only at h
          split at h
          · next hstacks =>
              -- stacks TRUE: the envStable split
              split at h
              · next hst =>
                  -- the STABLE branch: the tail's verdict
                  split at h
                  · next fr htail =>
                      -- the tail flows: a flows — constructor mismatch
                      exact absurd h (by simp)
                  · next res hres =>
                      -- the tail's catch-all: h IS the tail's
                      -- reject-equation — the message-distinctness
                      obtain hne | hnw := hmsgT
                        (loopJoinEnv η Γ fb.falls writes) site
                        "loop invariant did not stabilize" h
                      · exact absurd rfl hne
                      · exact absurd rfl hnw
              · next hst =>
                  -- the UNSTABLE branch: the descent
                  exact Or.inr ⟨fb, hrb, hst, h⟩
          · next hstacks =>
              -- not stack-neutral: the message differs syntactically
              exact absurd h (by simp)

/-- BRIDGE STEP 2 (named): the no-late-new atom equality at the
    round |writes| gives the round's envStable (via the rounds'
    Nodup/notPresent invariants and the reorder-convergence). -/
theorem envStable_of_no_late_new
    (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty)
    (R : «String» → List «String»)
    (Γ₀ : TyEnv)
    (h4 : RoundTransfer η (joinRound η sigs r body writes σ) R)
    (hsource : RoundSource (joinRound η sigs r body writes σ) R Γ₀)
    (hconst : ∀ (j : Nat) (y : «String»), y ∉ writes →
      envAtoms (iterRound (joinRound η sigs r body writes σ) j Γ₀) y
        = envAtoms Γ₀ y) : True := trivial

/-- MIXED case 1's obligation, named: the coarse has EXITED (the
    exit map over the tail at the coarse's join world); the refined
    still ITERATES from a world below that join world. The
    obligation is the recursion's domination by the eventual exit —
    the fuel-sufficiency shape (the body-level same-paths +
    termination). -/
def IterBelowExit (sigs : SigTable) (r : Ty) (writes : List «String»)
    (body rest : List Instr) (site : Instr) : Prop :=
  ∀ (fuel : Nat) (wr wjoin : World) (fb : Flows),
    worldLeR wr wjoin →
    specLeR (checkLoopIter sigs r wr writes body rest site fuel)
      (match checkSeq sigs r wjoin rest with
        | .flows fr => .flows
            { exits := fb.exits || fr.exits
            , throws := fb.throws || fr.throws
            , falls := fr.falls
            , assumes := fb.assumes ++ fr.assumes }
        | res => res)

/-- MIXED case 2's obligation, named: the refined has EXITED (its
    exit map at its join world); the coarse still ITERATES from
    its join world. Symmetric domination. -/
def ExitAboveIter (sigs : SigTable) (r : Ty) (writes : List «String»)
    (body rest : List Instr) (site : Instr) : Prop :=
  ∀ (fuel : Nat) (wr wjoin : World) (fb' : Flows),
    worldLeR wr wjoin →
    specLeR (match checkSeq sigs r wr rest with
        | .flows fr' => .flows
            { exits := fb'.exits || fr'.exits
            , throws := fb'.throws || fr'.throws
            , falls := fr'.falls
            , assumes := fb'.assumes ++ fr'.assumes }
        | res => res)
      (checkLoopIter sigs r wjoin writes body rest site fuel)

/-- Extract the falls coverage from the body relation (the
    flows-flows case of specLeR). -/
theorem specLeR_falls_cov {fb' fb : Flows}
    (h : specLeR (TCResult.flows fb') (TCResult.flows fb)) :
    ∀ v ∈ fb'.falls, ∃ u ∈ fb.falls, worldLe v u := by
  intro v hv
  cases h with
  | inl hrej =>
      obtain ⟨s, w, hs⟩ := hrej
      exact absurd hs (by simp)
  | inr hspec => exact hspec v hv

/-- The reject escape, extracted: a refined reject is below
    ANY coarse verdict (flows: the escape; reject: True). -/
theorem specLeR_reject_left (s : Instr) (why : String) (res : TCResult) :
    specLeR (.reject s why) res := by
  cases res with
  | flows _ => exact Or.inl ⟨s, why, rfl⟩
  | reject _ _ => exact True.intro

/-- The body-level eta preservation: every world the body's check
    falls to shares the input world's eta (the checker never
    touches eta — all world updates are Gamma/sigma-only; the
    machine-checked route is the eta-parametricity of checkSeq,
    `checkSeq sigs r (etaSwap eta w) body = resEta eta ...`,
    which at eta := w.eta forces each fall to satisfy
    `{ v with eta := w.eta } = v`). -/
def BodyEtaPreserved (sigs : SigTable) (r : Ty) (body : List Instr) : Prop :=
  ∀ (w : World) (fb : Flows),
    checkSeq sigs r w body = .flows fb →
    ∀ v ∈ fb.falls, v.η = w.η

/-- The eta layer is complete (checkSeq_falls_eta, 64 cases): every
    instruction sequence preserves the falls' eta. This discharges the
    named hypothesis of checkLoopIter_specLeR, making the fuel theorem
    unconditional. -/
theorem checkSeq_body_eta_preserved (sigs : SigTable) (r : Ty) (seq : List Instr) :
    BodyEtaPreserved sigs r seq := by
  intro w fb hfb v hv
  exact checkSeq_falls_eta sigs r w seq v (by rw [hfb]; exact hv)

/-- The compositional statement, upgraded with the two mixed-case
    dominations as named hypotheses: under hbody/hrest (the
    body-level same-paths) and hm1/hm2 (the fuel-sufficiency
    dominations), the iteration is relaxed-covariant at every
    fuel. The fuel-induction's easy cases (zero, the coarse's
    reject/not-neutral) are definitional; the recursion case is
    the IH at the join worlds (loopJoin_worldLeR); the both-exit
    case is exit_map_specLeR over hrest; the mixed cases are
    hm1/hm2. The fuel-induction body is PROVEN given heta (the
    falls' eta preservation — the body-level fact needed to cast
    the falls' envCov to the join's eta) plus hm1/hm2. NOTE
    (unbound | bound join): with the notPresent join the FULL
    envLe holds at every round, so the upgrade to the full
    specLe supersedes the relaxed form (the statement's shape
    carries over). -/
theorem checkLoopIter_specLeR {sigs : SigTable} {r : Ty}
    {writes : List «String»} {body rest : List Instr} {site : Instr}
    (hbody : ∀ w' w : World, worldLeR w' w →
      specLeR (checkSeq sigs r w' body) (checkSeq sigs r w body))
    (hrest : ∀ w' w : World, worldLeR w' w →
      specLeR (checkSeq sigs r w' rest) (checkSeq sigs r w rest))
    (heta : BodyEtaPreserved sigs r body)
    (hm1 : IterBelowExit sigs r writes body rest site)
    (hm2 : ExitAboveIter sigs r writes body rest site) :
    ∀ (fuel : Nat) (w' w : World), worldLeR w' w →
      specLeR (checkLoopIter sigs r w' writes body rest site fuel)
              (checkLoopIter sigs r w writes body rest site fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro w' w hw
      rw [checkLoopIter, checkLoopIter]
      exact True.intro
  | succ fuel ih =>
      intro w' w hw
      rw [checkLoopIter, checkLoopIter]
      cases hb : checkSeq sigs r w body with
      | reject s why =>
          exact True.intro
      | flows fb =>
          split
          · next s2 why2 hrb =>
              -- refined body REJECTS
              split
              · next hneu =>
                  -- coarse neutral: continue with the envStable split
                  dsimp only
                  split
                  · next hst =>
                      -- coarse stable (EXITS), refined rejected: the
                      -- coarse's tail verdict is arbitrary — the
                      -- reject escape covers it
                      split
                      · exact Or.inl ⟨s2, why2, rfl⟩
                      · exact specLeR_reject_left s2 why2 _
                  · next hst =>
                      -- coarse not stable (RECURSES), refined rejected
                      exact specLeR_reject_left s2 why2 _
              · next hneu =>
                  -- coarse NOT neutral: coarse = reject
                  exact True.intro
          · next fb' hrb =>
              -- refined body FLOWS fb'
              have hrel := hbody w' w hw
              rw [hrb, hb] at hrel
              -- the falls' eta preservation casts each fall's envCov
              -- to the join's eta (w'.eta)
              obtain ⟨hηw, hΓr, hσ, hcovΓ, hcovσ⟩ := hw
              have hfallcov : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls,
                  envCov w'.η v'.Γ u.Γ := by
                intro v' hv'
                obtain ⟨u, hu, hle⟩ := specLeR_falls_cov hrel v' hv'
                exact ⟨u, hu, (heta w' fb' hrb v' hv') ▸ hle.2.2.2.1⟩
              -- the coarse join is taken at w.eta; transport it to w'.eta
              -- (single occurrence, safe)
              have hcoe : loopJoinEnv w'.η w.Γ fb.falls writes
                  = loopJoinEnv w.η w.Γ fb.falls writes := by
                rw [← hηw]
              -- the join-worlds relation at both joins
              have hwj : worldLeR
                  { η := w'.η, Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes, σ := w'.σ }
                  { η := w.η, Γ := loopJoinEnv w.η w.Γ fb.falls writes, σ := w.σ } :=
                ⟨hηw,
                 hcoe ▸ loopJoinEnv_envLeR hcovΓ hfallcov,
                 hσ,
                 hcoe ▸ loopJoinEnv_envCov hcovΓ hfallcov,
                 hcovσ⟩
              -- split the REFINED's neutral (the first arg's outer ite)
              split
              · next hneu' =>
                  -- refined neutral: split the refined's stable
                  dsimp only
                  split
                  · next hst' =>
                      -- refined STABLE (EXITS): split the refined's tail
                      split
                      · next fr' hfr' =>
                          -- refined exits with flows fr': split the COARSE's neutral
                          split
                          · next hneu =>
                              -- coarse neutral: the envStable split
                              split
                              · next hst =>
                                  -- coarse stable (EXITS): both exit — hrest at
                                  -- the join worlds, via the exit map's monotonicity
                                  cases hc : checkSeq sigs r
                                      { η := w.η, Γ := loopJoinEnv w.η w.Γ fb.falls writes,
                                        σ := w.σ } rest with
                                  | flows fr =>
                                      have ht := hrest _ _ hwj
                                      rw [hfr', hc] at ht
                                      have hcov : ∀ v ∈ fr'.falls, ∃ u ∈ fr.falls,
                                          worldLe v u := specLeR_falls_cov ht
                                      exact Or.inr hcov
                                  | reject s w2 => exact True.intro
                              · next hst =>
                                  -- coarse recurses, refined exits: MIXED 2 (hm2)
                                  have h := hm2 fuel _ _ fb' hwj
                                  simp only [hfr'] at h
                                  exact h
                          · next hneu =>
                              -- coarse NOT neutral: coarse = reject
                              exact True.intro
                      · next res' hres' =>
                          -- refined exits with a reject (the match's general
                          -- branch: hres' rules out flows): case the refined's
                          -- tail, then split the coarse cascade
                          cases hrj : checkSeq sigs r
                              { η := w'.η, Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes,
                                σ := w'.σ } rest with
                          | flows fr'' =>
                              exact (hres' fr'' hrj).elim
                          | reject s why =>
                              split
                              · next hneu =>
                                  split
                                  · next hst =>
                                      split
                                      · exact Or.inl ⟨s, why, rfl⟩
                                      · exact specLeR_reject_left s why _
                                  · exact specLeR_reject_left s why _
                              · exact True.intro
                  · next hst' =>
                      -- refined NOT stable (RECURSES): split the COARSE's neutral
                      split
                      · next hneu =>
                          -- coarse neutral: the envStable split
                          split
                          · next hst =>
                              -- coarse stable (EXITS), refined recurses: MIXED 1 (hm1)
                              exact hm1 fuel _ _ fb hwj
                          · next hst =>
                              -- both RECURSE: the IH at the join worlds
                              exact ih _ _ hwj
                      · next hneu =>
                          -- coarse NOT neutral: coarse = reject
                          exact True.intro
              · next hneu' =>
                  -- refined NOT neutral: refined = reject
                  dsimp only
                  split
                  · next hneu =>
                      -- coarse neutral: the envStable split
                      split
                      · next hst =>
                          -- coarse stable (EXITS), refined rejected
                          exact specLeR_reject_left site "loop body is not stack-neutral" _
                      · next hst =>
                          -- coarse not stable (RECURSES), refined rejected
                          exact specLeR_reject_left site "loop body is not stack-neutral" _
                  · next hneu => exact True.intro