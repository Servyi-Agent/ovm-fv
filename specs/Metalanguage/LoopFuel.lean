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

/-- The per-variable atom set of an environment. -/
def envAtoms (Γ : TyEnv) (x : «String») : List VTy :=
  (tyLookup Γ x).getD []

/-- The n-fold round iteration. -/
def iterRound (step : TyEnv → TyEnv) : Nat → TyEnv → TyEnv
  | 0, Γ => Γ
  | n + 1, Γ => step (iterRound step n Γ)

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

/-- One concrete round: join the falls of the body checked at the
    current environment (the eval stack is the fixed loop-entry
    stack). -/
def joinRound (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty)
    (Γ : TyEnv) : TyEnv :=
  match checkSeq sigs r { η := η, Γ := Γ, σ := σ } body with
  | .flows fb => loopJoinEnv η Γ fb.falls writes
  | .reject _ _ => Γ

theorem tyLookup_append (Γ₁ Γ₂ : TyEnv) (x : «String») :
    tyLookup (Γ₁ ++ Γ₂) x =
      (tyLookup Γ₁ x).orElse (fun _ => tyLookup Γ₂ x) := by
  induction Γ₁ with
  | nil => rfl
  | cons hd Γ ih =>
      obtain ⟨n, t⟩ := hd
      cases h : n == x with
      | true =>
          simp only [tyLookup, h, List.cons_append]
          rfl
      | false =>
          simp only [tyLookup, h, List.cons_append]
          exact ih

/-- A successful lookup witnesses a pair in the list. -/
theorem tyLookup_some_mem : ∀ (Γ : TyEnv) (x : «String») (t : Ty),
    tyLookup Γ x = some t → (x, t) ∈ Γ := by
  intro Γ
  induction Γ with
  | nil => intro x t h; exact absurd h (by simp [tyLookup])
  | cons hd Γ ih =>
      obtain ⟨n, t₀⟩ := hd
      intro x t h
      simp only [tyLookup] at h
      split at h
      · next hnx =>
          have hnx' : n = x := eq_of_beq hnx
          subst hnx'
          injection h with ht
          subst ht
          exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih x t h)

/-- The per-variable join binding (the filterMap body of
    loopJoinEnv, named for stable matching). The binding is the JOIN
    TYPE unbound | bound: notPresent is ALWAYS in the join, so both
    the unbound world (notPresent) and the bound worlds (the cur and
    the gen atoms) sit below it, and a later presence test splits
    into BOTH branches — every if after the loop is checked. -/
def joinBinding (η : HeapCallableTy) (Γ : TyEnv) (falls : Worlds)
    (x : «String») : Option («String» × Ty) :=
  let ts := falls.flatMap (fun u =>
    match tyLookup u.Γ x with
    | some t => [t]
    | none => [])
  let cur := (tyLookup Γ x).getD []
  some (x, eraseDups (VTy.notPresent :: cur ++ generalizeTy η ts.flatten))

theorem loopJoinEnv_eq (η : HeapCallableTy) (Γ : TyEnv) (falls : Worlds)
    (xs : List «String») :
    loopJoinEnv η Γ falls xs
      = xs.filterMap (joinBinding η Γ falls) ++ Γ := rfl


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


/-- Every joined pair's binding is eraseDups (cur ++ gen). -/
theorem joinBinding_shape (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) :
    ∀ (xs : List «String») (p : «String» × Ty),
      p ∈ xs.filterMap (joinBinding η Γ falls) →
      p.2 = eraseDups (VTy.notPresent ::
        ((tyLookup Γ p.1).getD [] ++ generalizeTy η
          ((List.flatMap (fun u =>
            match tyLookup u.Γ p.1 with
            | some t => [t]
            | none => []) falls).flatten))) := by
  intro xs p hp
  rcases List.mem_filterMap.mp hp with ⟨y, hy, hfy⟩
  unfold joinBinding at hfy
  injection hfy with hp'
  subst hp'
  rfl

/-- The joinBinding output binding, spelled with the explicit
    collected-bindings term (no existential witness). -/
theorem joinBinding_shape' (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) :
    ∀ (xs : List «String») (x : «String») (binding : Ty),
      (x, binding) ∈ xs.filterMap (joinBinding η Γ falls) →
      binding = eraseDups (VTy.notPresent ::
        ((tyLookup Γ x).getD [] ++ generalizeTy η
          ((List.flatMap (fun u =>
            match tyLookup u.Γ x with
            | some t => [t]
            | none => []) falls).flatten))) := by
  intro xs x binding hb
  exact joinBinding_shape η Γ falls xs (x, binding) hb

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

/-- Every pair produced by joinBinding carries its input name. -/
theorem joinBinding_name (η : HeapCallableTy) (Γ : TyEnv) (falls : Worlds) :
    ∀ (xs : List «String») (p : «String» × Ty),
      p ∈ xs.filterMap (joinBinding η Γ falls) → p.1 ∈ xs := by
  intro xs p hp
  rcases List.mem_filterMap.mp hp with ⟨y, hy, hfy⟩
  unfold joinBinding at hfy
  injection hfy with hp'
  subst hp'
  exact hy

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

/-- Generalization is covariant on the atom grid — at the
    atomCov level, because the object-location case
    (gen (isValue (obj l)) = anyValue (.obj (eta l)) below
    anyValue (.obj b)) needs exactly the eta-agreement the
    decAgree component carries. -/
theorem genAtom_cov (η : HeapCallableTy) : ∀ (a' a : VTy),
    atomCov η a' a →
    atomCov η (generalizeAtom η a') (generalizeAtom η a) := by
  intro a'
  induction a' with
  | complN p ih =>
      intro a h
      cases a with
      | complN q =>
          unfold atomCov at h ⊢
          obtain ⟨ht, hd, hp⟩ := h
          have ihpq := ih q hp
          refine ⟨?_, ?_, ?_⟩
          · show tmovesV (generalizeAtom η p) (generalizeAtom η q) = Bool.true
            exact atomCov_tmoves ihpq
          · exact decAgree_complN
          · show atomCov η (generalizeAtom η p) (generalizeAtom η q)
            exact ihpq
      | complT => exact Bool.noConfusion (atomCov_tmoves h)
      | anyValue c => exact Bool.noConfusion (atomCov_tmoves h)
      | isValue v => exact Bool.noConfusion (atomCov_tmoves h)
      | desc fs => exact Bool.noConfusion (atomCov_tmoves h)
      | notPresent => exact Bool.noConfusion (atomCov_tmoves h)
  | complT =>
      intro a h
      cases a with
      | complT => exact h
      | complN q => exact Bool.noConfusion (atomCov_tmoves h)
      | anyValue c => exact Bool.noConfusion (atomCov_tmoves h)
      | isValue v => exact Bool.noConfusion (atomCov_tmoves h)
      | desc fs => exact Bool.noConfusion (atomCov_tmoves h)
      | notPresent => exact Bool.noConfusion (atomCov_tmoves h)
  | anyValue c' =>
      intro a h
      cases a with
      | anyValue c => exact h
      | complN q => exact Bool.noConfusion (atomCov_tmoves h)
      | complT => exact Bool.noConfusion (atomCov_tmoves h)
      | isValue v => exact Bool.noConfusion (atomCov_tmoves h)
      | desc fs => exact Bool.noConfusion (atomCov_tmoves h)
      | notPresent => exact Bool.noConfusion (atomCov_tmoves h)
  | notPresent =>
      intro a h
      cases a with
      | notPresent => exact h
      | complN q => exact Bool.noConfusion (atomCov_tmoves h)
      | complT => exact Bool.noConfusion (atomCov_tmoves h)
      | anyValue c => exact Bool.noConfusion (atomCov_tmoves h)
      | isValue v => exact Bool.noConfusion (atomCov_tmoves h)
      | desc fs => exact Bool.noConfusion (atomCov_tmoves h)
  | desc fs' =>
      intro a h
      cases a with
      | desc fs => exact atomCov_refl _ _
      | anyValue c =>
          cases c with
          | desc => exact atomCov_refl _ _
          | undef => exact Bool.noConfusion (atomCov_tmoves h)
          | null => exact Bool.noConfusion (atomCov_tmoves h)
          | bool => exact Bool.noConfusion (atomCov_tmoves h)
          | num => exact Bool.noConfusion (atomCov_tmoves h)
          | str => exact Bool.noConfusion (atomCov_tmoves h)
          | obj b => exact Bool.noConfusion (atomCov_tmoves h)
          | list => exact Bool.noConfusion (atomCov_tmoves h)
      | complN q => exact Bool.noConfusion (atomCov_tmoves h)
      | complT => exact Bool.noConfusion (atomCov_tmoves h)
      | isValue v => exact Bool.noConfusion (atomCov_tmoves h)
      | notPresent => exact Bool.noConfusion (atomCov_tmoves h)
  | isValue v' =>
      intro a h
      cases a with
      | isValue v =>
          have hv : v' = v := eq_of_beq (atomCov_tmoves h)
          subst hv
          exact atomCov_refl _ _
      | anyValue c =>
          cases v' with
          | obj loc =>
              cases c with
              | obj b =>
                  unfold atomCov at h
                  obtain ⟨ht, hd, hp⟩ := h
                  have heta : η loc = b := by
                    have h1 := hd "IsCallable" (isCallableAtom η) rfl
                    exact h1
                  show atomCov η (VTy.anyValue (.obj (η loc)))
                    (VTy.anyValue (.obj b))
                  rw [heta]
                  exact atomCov_refl _ _
              | undef | null | bool | num | str | list | desc =>
                  exact Bool.noConfusion (atomCov_tmoves h)
          | undefined =>
              have hc : Ctor.undef = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | null =>
              have hc : Ctor.null = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | boolean b =>
              have hc : Ctor.bool = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | number n =>
              have hc : Ctor.num = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | str s =>
              have hc : Ctor.str = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | listV vs =>
              have hc : Ctor.list = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | descV d =>
              have hc : Ctor.desc = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
          | compl abrupt w =>
              have hc : Ctor.undef = c := of_decide_eq_true (atomCov_tmoves h)
              subst hc
              exact atomCov_refl _ _
      | complN q => exact Bool.noConfusion (atomCov_tmoves h)
      | complT => exact Bool.noConfusion (atomCov_tmoves h)
      | desc fs => exact Bool.noConfusion (atomCov_tmoves h)
      | notPresent => exact Bool.noConfusion (atomCov_tmoves h)

/-- Type-level generalization covariance. -/
theorem genTy_cov {η : HeapCallableTy} {t' t : Ty}
    (h : tyCov η t' t) : tyCov η (generalizeTy η t') (generalizeTy η t) := by
  intro a' ha'
  have hmem : a' ∈ List.map (generalizeAtom η) t' :=
    (mem_eraseDups a' (List.map (generalizeAtom η) t')).mp ha'
  rcases List.mem_map.mp hmem with ⟨b', hb', hgen⟩
  obtain ⟨b, hb, hcov⟩ := h b' hb'
  refine ⟨generalizeAtom η b, ?_, ?_⟩
  · exact (mem_eraseDups (generalizeAtom η b)
      (List.map (generalizeAtom η) t)).mpr
      (List.mem_map.mpr ⟨b, hb, rfl⟩)
  · rw [← hgen]
    exact genAtom_cov η b' b hcov

/-- Coverage survives deduplication. -/
theorem tyCov_eraseDups {η : HeapCallableTy} {L' L : Ty}
    (h : tyCov η L' L) : tyCov η (eraseDups L') (eraseDups L) := by
  intro a' ha'
  have hmem : a' ∈ L' := (mem_eraseDups a' L').mp ha'
  obtain ⟨a, ha, hc⟩ := h a' hmem
  exact ⟨a, (mem_eraseDups a L).mpr ha, hc⟩

/-- A pair in the list makes the lookup answer something. -/
theorem tyLookup_mem_some : ∀ (L : TyEnv) (x : «String») (t : Ty),
    (x, t) ∈ L → tyLookup L x ≠ none := by
  intro L
  induction L with
  | nil => intro x t h; exact absurd h (by simp)
  | cons pr L ih =>
      obtain ⟨n, t₀⟩ := pr
      intro x t h
      show (if n == x then some t₀ else tyLookup L x) ≠ none
      cases hnx : n == x with
      | true =>
          show some t₀ ≠ none
          intro hc
          exact absurd hc (by simp)
      | false =>
          refine ih x t ?_
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h' (by
              intro heq
              injection heq with hfst _
              rw [hfst] at hnx
              simp at hnx)
          · exact h'

/-- The falls' x-binding collections are covered fall by fall. -/
theorem falls_bindings_cov {η : HeapCallableTy} {falls' falls : Worlds}
    (x : «String»)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    ∀ t' ∈ (List.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => []) falls'),
      ∃ t ∈ (List.flatMap (fun u =>
        match tyLookup u.Γ x with
        | some t => [t]
        | none => []) falls),
        tyCov η t' t := by
  intro t' ht'
  rcases List.mem_flatMap.mp ht' with ⟨v', hv', hfv'⟩
  cases hlook' : tyLookup v'.Γ x with
  | none =>
      rw [hlook'] at hfv'
      exact absurd hfv' (by simp)
  | some b' =>
      rw [hlook'] at hfv'
      have hfv2 : t' ∈ [b'] := hfv'
      have hbt : b' = t' := by
        cases List.mem_cons.mp hfv2 with
        | inl h => exact h.symm
        | inr h => exact absurd h (by simp)
      obtain ⟨u, hu, huc⟩ := hcov v' hv'
      obtain ⟨b, hb, hbc⟩ := huc x b' hlook'
      refine ⟨b, List.mem_flatMap.mpr ⟨u, hu, ?_⟩, hbt ▸ hbc⟩
      rw [hb]
      exact List.mem_cons_self ..

/-- Coverage of the collected bindings flattens. -/
theorem flatten_cov {η : HeapCallableTy} {L' L : List Ty}
    (h : ∀ t' ∈ L', ∃ t ∈ L, tyCov η t' t) :
    tyCov η L'.flatten L.flatten := by
  intro a' ha'
  rcases List.mem_flatten.mp ha' with ⟨t', ht', hat'⟩
  obtain ⟨t, ht, htc⟩ := h t' ht'
  obtain ⟨a, ha, hac⟩ := htc a' hat'
  exact ⟨a, List.mem_flatten.mpr ⟨t, ht, ha⟩, hac⟩

/- ## THE JOIN COVARIANCE. -/

/-- A joinBinding output carries its input's name. -/
theorem joinBinding_out_fst (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) (y : «String») (out : «String» × Ty)
    (h : joinBinding η Γ falls y = some out) : out.1 = y := by
  unfold joinBinding at h
  injection h with hp
  exact (congrArg Prod.fst hp).symm

/-- The unbound | bound join type: EVERY variable gets a pair —
    joinBinding is always some (notPresent is the unbound
    witness). This is what makes the join's coverage structural:
    a pair's existence no longer depends on the falls. -/
theorem joinBinding_always (η : HeapCallableTy) (Γ : TyEnv) (falls : Worlds)
    (x : «String») :
    ∃ binding, joinBinding η Γ falls x = some (x, binding) := by
  exact ⟨_, rfl⟩

/-- The unbound witness heads a covered binding pair. -/
theorem tyCov_cons_head {η : HeapCallableTy} {a : VTy} {L' L : Ty}
    (h : tyCov η L' L) (ha : atomCov η a a) :
    tyCov η (a :: L') (a :: L) := by
  intro a' hmem
  rcases List.mem_cons.mp hmem with heq | htl
  · refine ⟨a, List.mem_cons_self .., ?_⟩
    rw [heq]
    exact ha
  · obtain ⟨b, hb, hbc⟩ := h a' htl
    exact ⟨b, List.mem_cons.mpr (Or.inr hb), hbc⟩

/-- The current binding's coverage under the Option.getD reading. -/
theorem envCov_getD_cov {η : HeapCallableTy} {Γ' Γ : TyEnv}
    (hΓ : envCov η Γ' Γ) (x : «String») :
    tyCov η ((tyLookup Γ' x).getD []) ((tyLookup Γ x).getD []) := by
  intro a' ha'
  cases hΓ'l : tyLookup Γ' x with
  | none => rw [hΓ'l] at ha'; exact absurd ha' (by simp)
  | some b' =>
      rw [hΓ'l] at ha'
      obtain ⟨b, hb, hbc⟩ := hΓ x b' hΓ'l
      obtain ⟨a, ha, hac⟩ := hbc a' ha'
      refine ⟨a, ?_, hac⟩
      cases hΓl : tyLookup Γ x with
      | none => rw [hΓl] at hb; exact absurd hb (by simp)
      | some b₂ =>
          have hb₂ : b₂ = b := Option.some.inj (hΓl.symm.trans hb)
          rw [hb₂]
          exact ha

/-- THE JOIN COVARIANCE (envCov): under coverage of the starting
    environments and of the falls, the refined join's bindings
    are covered by the coarse join's — the envCov half of the
    worldLe between loop iterations (case58/60). -/
theorem loopJoinEnv_envCov {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»}
    (hΓ : envCov η Γ' Γ)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    envCov η (loopJoinEnv η Γ' falls' xs) (loopJoinEnv η Γ falls xs) := by
  intro x t' hlook
  rw [loopJoinEnv_eq, tyLookup_append] at hlook
  rw [loopJoinEnv_eq, tyLookup_append]
  cases hJ' : tyLookup (xs.filterMap (joinBinding η Γ' falls')) x with
  | none =>
      -- no refined pair: x ∉ xs, so no coarse pair either — both
      -- joins fall back to the input environments
      rw [hJ'] at hlook
      cases hΓ' : tyLookup Γ' x with
      | none => rw [hΓ'] at hlook; exact absurd hlook (by simp)
      | some b' =>
          rw [hΓ'] at hlook
          have hb't' : b' = t' := Option.some.inj hlook
          subst hb't'
          obtain ⟨b, hb, hbc⟩ := hΓ x b' hΓ'
          cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
          | none =>
              exact ⟨b, hb, hbc⟩
          | some t =>
              -- impossible: a coarse pair forces x ∈ xs, and then
              -- the refined join has a pair too
              have hpair : (x, t) ∈ xs.filterMap (joinBinding η Γ falls) :=
                tyLookup_some_mem _ x t hJ
              have hxmem : x ∈ xs := joinBinding_name η Γ falls xs (x, t) hpair
              obtain ⟨binding', hsome'⟩ := joinBinding_always η Γ' falls' x
              exact absurd hJ' (tyLookup_mem_some _ x binding'
                (List.mem_filterMap.mpr ⟨x, hxmem, hsome'⟩))
  | some t₁' =>
      rw [hJ'] at hlook
      have hlook2 : some t₁' = some t' := hlook
      have ht₁'t' : t₁' = t' := Option.some.inj hlook2
      subst ht₁'t'
      have hpair' : (x, t₁') ∈ xs.filterMap (joinBinding η Γ' falls') :=
        tyLookup_some_mem _ x t₁' hJ'
      have hxmem : x ∈ xs := joinBinding_name η Γ' falls' xs (x, t₁') hpair'
      -- the coarse pair exists directly: joinBinding is ALWAYS some
      obtain ⟨binding, hsomeC⟩ := joinBinding_always η Γ falls x
      cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
      | none =>
          exact absurd hJ (tyLookup_mem_some _ x binding
            (List.mem_filterMap.mpr ⟨x, hxmem, hsomeC⟩))
      | some t =>
          refine ⟨t, ?_, ?_⟩
          · rfl
          · have ht := joinBinding_shape' η Γ falls xs x t
              (tyLookup_some_mem _ x t hJ)
            have hshape' := joinBinding_shape' η Γ' falls' xs x t₁' hpair'
            rw [ht, hshape']
            -- notPresent :: (cur ++ gen): the unbound witness covers
            -- itself; the cur side routes through the input envCov;
            -- the gen side through the falls coverage
            exact tyCov_eraseDups (tyCov_cons_head
              (tyCov_append (envCov_getD_cov hΓ x)
                (genTy_cov (flatten_cov (falls_bindings_cov x hcov))))
              (atomCov_refl η VTy.notPresent))

/-- Coverage implies refinement on the atom grid. -/
theorem tyCov_tyle {η : HeapCallableTy} {t' t : Ty}
    (h : tyCov η t' t) : tyLe t' t := by
  unfold tyLe tmoves
  simp only [List.all_eq_true]
  intro a' ha'
  obtain ⟨a, ha, hac⟩ := h a' ha'
  exact List.any_eq_true.mpr ⟨a, ha, atomCov_tmoves hac⟩

/-- The per-atom reading of tmoves. -/
theorem tmoves_true_iff {t u : Ty} :
    tmoves t u = Bool.true ↔
      ∀ a' ∈ t, ∃ a ∈ u, tmovesV a' a = Bool.true := by
  constructor
  · intro h a' ha'
    have hany := List.all_eq_true.mp h a' ha'
    obtain ⟨a, ha, haa⟩ := List.any_eq_true.mp hany
    exact ⟨a, ha, haa⟩
  · intro h
    refine List.all_eq_true.mpr ?_
    intro a' ha'
    obtain ⟨a, ha, haa⟩ := h a' ha'
    exact List.any_eq_true.mpr ⟨a, ha, haa⟩

/-- Refinement distributes over append. -/
theorem tyLe_append {A' A B' B : Ty}
    (hA : tyLe A' A) (hB : tyLe B' B) : tyLe (A' ++ B') (A ++ B) := by
  show tmoves (A' ++ B') (A ++ B) = Bool.true
  rw [tmoves_true_iff]
  intro a' ha'
  rcases List.mem_append.mp ha' with h | h
  · obtain ⟨a, ha, haa⟩ := (tmoves_true_iff.mp hA) a' h
    exact ⟨a, List.mem_append.mpr (Or.inl ha), haa⟩
  · obtain ⟨a, ha, haa⟩ := (tmoves_true_iff.mp hB) a' h
    exact ⟨a, List.mem_append.mpr (Or.inr ha), haa⟩

/-- Refinement survives deduplication. -/
theorem tyLe_eraseDups {L' L : Ty} (h : tyLe L' L) :
    tyLe (eraseDups L') (eraseDups L) := by
  show tmoves (eraseDups L') (eraseDups L) = Bool.true
  rw [tmoves_true_iff]
  intro a' ha'
  obtain ⟨a, ha, haa⟩ :=
    (tmoves_true_iff.mp h) a' ((mem_eraseDups a' L').mp ha')
  exact ⟨a, (mem_eraseDups a L).mpr ha, haa⟩

/-- Generalization is covariant at the refinement level. -/
theorem genTy_tyle {η : HeapCallableTy} {t' t : Ty} (h : tyCov η t' t) :
    tyLe (generalizeTy η t') (generalizeTy η t) :=
  tyCov_tyle (genTy_cov h)

/-- The unbound witness heads a refined binding pair. -/
theorem tyLe_cons_head {a : VTy} {L' L : Ty}
    (h : tyLe L' L) :
    tyLe (a :: L') (a :: L) := by
  rw [tyLe, tmoves_true_iff]
  intro a' hmem
  rcases List.mem_cons.mp hmem with heq | htl
  · refine ⟨a, List.mem_cons_self .., ?_⟩
    rw [heq]
    exact tmovesV_refl a
  · obtain ⟨b, hb, hbc⟩ := (tmoves_true_iff.mp h) a' htl
    exact ⟨b, List.mem_cons.mpr (Or.inr hb), hbc⟩

/-- The empty binding refines below anything. -/
theorem tyLe_nil (u : Ty) : tyLe [] u := by
  show tmoves [] u = Bool.true
  rfl

/-- The current binding's refinement under the Option.getD reading. -/
theorem envCov_getD_tyle {η : HeapCallableTy} {Γ' Γ : TyEnv}
    (hΓ : envCov η Γ' Γ) (x : «String») :
    tyLe ((tyLookup Γ' x).getD []) ((tyLookup Γ x).getD []) := by
  cases hΓ'l : tyLookup Γ' x with
  | none => exact tyLe_nil _
  | some b' =>
      obtain ⟨b, hb, hbc⟩ := hΓ x b' hΓ'l
      cases hΓl : tyLookup Γ x with
      | none => rw [hΓl] at hb; exact absurd hb (by simp)
      | some b₂ =>
          have hb₂ : b₂ = b := Option.some.inj (hΓl.symm.trans hb)
          rw [hb₂]
          exact tyCov_tyle hbc

/-- THE JOIN'S REFINEMENT (the envLe second component): under
    coverage of the environments and the falls, every refined
    join binding refines below a coarse join binding. -/
theorem loopJoinEnv_envLe_le {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»}
    (hΓ : envCov η Γ' Γ)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    ∀ (x : «String») (t' : Ty),
      tyLookup (loopJoinEnv η Γ' falls' xs) x = some t' →
      ∃ t, tyLookup (loopJoinEnv η Γ falls xs) x = some t ∧ tyLe t' t := by
  intro x t' hlook
  rw [loopJoinEnv_eq, tyLookup_append] at hlook
  rw [loopJoinEnv_eq, tyLookup_append]
  cases hJ' : tyLookup (xs.filterMap (joinBinding η Γ' falls')) x with
  | none =>
      -- no refined pair: x ∉ xs, so no coarse pair either — both
      -- joins fall back to the input environments
      rw [hJ'] at hlook
      cases hΓ' : tyLookup Γ' x with
      | none => rw [hΓ'] at hlook; exact absurd hlook (by simp)
      | some b' =>
          rw [hΓ'] at hlook
          have hb't' : b' = t' := Option.some.inj hlook
          subst hb't'
          obtain ⟨b, hb, hbc⟩ := hΓ x b' hΓ'
          cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
          | none =>
              exact ⟨b, hb, tyCov_tyle hbc⟩
          | some t =>
              -- impossible: a coarse pair forces x ∈ xs, and then
              -- the refined join has a pair too
              have hpair : (x, t) ∈ xs.filterMap (joinBinding η Γ falls) :=
                tyLookup_some_mem _ x t hJ
              have hxmem : x ∈ xs := joinBinding_name η Γ falls xs (x, t) hpair
              obtain ⟨binding', hsome'⟩ := joinBinding_always η Γ' falls' x
              exact absurd hJ' (tyLookup_mem_some _ x binding'
                (List.mem_filterMap.mpr ⟨x, hxmem, hsome'⟩))
  | some t₁' =>
      rw [hJ'] at hlook
      have hlook2 : some t₁' = some t' := hlook
      have ht₁'t' : t₁' = t' := Option.some.inj hlook2
      subst ht₁'t'
      have hpair' : (x, t₁') ∈ xs.filterMap (joinBinding η Γ' falls') :=
        tyLookup_some_mem _ x t₁' hJ'
      have hxmem : x ∈ xs := joinBinding_name η Γ' falls' xs (x, t₁') hpair'
      -- the coarse pair exists directly: joinBinding is ALWAYS some
      obtain ⟨binding, hsomeC⟩ := joinBinding_always η Γ falls x
      cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
      | none =>
          exact absurd hJ (tyLookup_mem_some _ x binding
            (List.mem_filterMap.mpr ⟨x, hxmem, hsomeC⟩))
      | some t =>
          refine ⟨t, ?_, ?_⟩
          · rfl
          · have ht := joinBinding_shape' η Γ falls xs x t
              (tyLookup_some_mem _ x t hJ)
            have hshape' := joinBinding_shape' η Γ' falls' xs x t₁' hpair'
            rw [ht, hshape']
            -- notPresent :: (cur ++ gen): the head moves to itself;
            -- the cur side through the input coverage; the gen side
            -- through the falls coverage
            exact tyLe_eraseDups (tyLe_cons_head
              (tyLe_append (envCov_getD_tyle hΓ x)
                (genTy_tyle (flatten_cov (falls_bindings_cov x hcov)))))

/-- The per-var binding-collection preservation (the body-level
    sourcing obligation's ts half, stated as a hypothesis). -/
def TsPreserved (falls' falls : Worlds) (xs : List «String») : Prop :=
  ∀ x ∈ xs, (List.flatMap (fun u =>
      match tyLookup u.Γ x with
      | some t => [t]
      | none => []) falls) ≠ [] →
    (List.flatMap (fun u =>
      match tyLookup u.Γ x with
      | some t => [t]
      | none => []) falls') ≠ []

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

/-- Option membership reads as an equation. -/
theorem mem_option_eq {a : Ty} : ∀ {o : Option Ty}, a ∈ o → o = some a := by
  intro o h
  cases o with
  | none => exact absurd h (by simp)
  | some b => cases h; rfl

/-- An equation gives Option membership. -/
theorem mem_option_of_eq {a : Ty} {o : Option Ty} (h : o = some a) : a ∈ o := by
  rw [h]
  rfl

/-- THE JOIN envLe, components 1 and 2: under the input envLe +
    envCov, the falls coverage, and the per-var ts-preservation,
    the joins agree on lookup existence and every refined join
    binding refines below a coarse one. With loopJoinEnv_envCov
    this gives the worldLe between loop iterations modulo the
    envLe's THIRD component (nonempty preservation: the coarse
    pair's gen side needs the gen-nonempty routing through
    TsPreserved — the same body-level shape) and the σ components
    (trivial: the round does not touch the stack). -/
theorem loopJoinEnv_envLe {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»}
    (hle : envLe Γ' Γ)
    (hcovΓ : envCov η Γ' Γ)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    (∀ (x : «String»),
        (tyLookup (loopJoinEnv η Γ' falls' xs) x).isSome
          = (tyLookup (loopJoinEnv η Γ falls xs) x).isSome)
    ∧ (∀ (x : «String»), ∀ t' ∈ tyLookup (loopJoinEnv η Γ' falls' xs) x,
        ∃ t ∈ tyLookup (loopJoinEnv η Γ falls xs) x, tyLe t' t) := by
  refine ⟨?_, ?_⟩
  · -- component 1: the pair exists on one side iff on the other
    -- (both are x ∈ xs, and joinBinding is always some)
    intro x
    cases hJ' : tyLookup (xs.filterMap (joinBinding η Γ' falls')) x with
    | none =>
        -- x ∉ xs: no coarse pair either — both fall back
        cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
        | none =>
            have h1 : tyLookup (loopJoinEnv η Γ' falls' xs) x = tyLookup Γ' x := by
              rw [loopJoinEnv_eq, tyLookup_append, hJ']
              rfl
            have h2 : tyLookup (loopJoinEnv η Γ falls xs) x = tyLookup Γ x := by
              rw [loopJoinEnv_eq, tyLookup_append, hJ]
              rfl
            rw [h1, h2]
            exact hle.1 x
        | some t =>
            -- impossible: a coarse pair forces x ∈ xs, and then the
            -- refined join has a pair too
            have hpair : (x, t) ∈ xs.filterMap (joinBinding η Γ falls) :=
              tyLookup_some_mem _ x t hJ
            have hxmem : x ∈ xs := joinBinding_name η Γ falls xs (x, t) hpair
            obtain ⟨binding', hsome'⟩ := joinBinding_always η Γ' falls' x
            exact absurd hJ' (tyLookup_mem_some _ x binding'
              (List.mem_filterMap.mpr ⟨x, hxmem, hsome'⟩))
    | some t₁' =>
        -- x ∈ xs: both pairs answer
        have hpair' : (x, t₁') ∈ xs.filterMap (joinBinding η Γ' falls') :=
          tyLookup_some_mem _ x t₁' hJ'
        have hxmem : x ∈ xs := joinBinding_name η Γ' falls' xs (x, t₁') hpair'
        obtain ⟨binding, hsomeC⟩ := joinBinding_always η Γ falls x
        have hc : tyLookup (xs.filterMap (joinBinding η Γ falls)) x ≠ none :=
          tyLookup_mem_some _ x binding
            (List.mem_filterMap.mpr ⟨x, hxmem, hsomeC⟩)
        rw [loopJoinEnv_eq, tyLookup_append, loopJoinEnv_eq, tyLookup_append,
            hJ']
        cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
        | none => exact absurd hJ hc
        | some t => rfl
  · -- component 2: the envLe_le wrapper at the Option membership
    intro x t' ht'
    obtain ⟨t, hlook, hle'⟩ :=
      loopJoinEnv_envLe_le (Γ' := Γ') (Γ := Γ) (falls' := falls') (falls := falls)
        (xs := xs) hcovΓ hcov x t' (mem_option_eq ht')
    exact ⟨t, mem_option_of_eq hlook, hle'⟩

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

/-- Core: if the refined input binds x nonempty, or some refined
    fall binds x nonempty, then the refined join's x-lookup answers
    a nonempty binding. -/
theorem loopJoinEnv_nonempty_src {η : HeapCallableTy} {Γ' : TyEnv}
    {falls' : Worlds} {xs : List «String»} (x : «String»)
    (hin : ∃ t'', tyLookup Γ' x = some t'' ∧ t'' ≠ []) :
    ∃ t' ∈ tyLookup (loopJoinEnv η Γ' falls' xs) x, t' ≠ [] := by
  obtain ⟨t'', ht''⟩ := hin
  rw [loopJoinEnv_eq, tyLookup_append]
  cases hJ' : tyLookup (List.filterMap (joinBinding η Γ' falls') xs) x with
  | none =>
      exact ⟨t'', ht''⟩
  | some tb' =>
      -- the unbound | bound join type: notPresent is ALWAYS in the
      -- pair binding — nonempty by construction, the input binding's
      -- nonemptiness is not even needed
      refine ⟨tb', rfl, ?_⟩
      have hmem : (x, tb') ∈ List.filterMap (joinBinding η Γ' falls') xs :=
        tyLookup_some_mem _ x tb' hJ'
      have hnp : VTy.notPresent ∈ tb' := by
        have hshape := joinBinding_shape' η Γ' falls' xs x tb' hmem
        rw [hshape]
        exact (mem_eraseDups _ _).mpr (List.mem_cons_self ..)
      cases tb' with
      | nil => exact absurd hnp (by simp)
      | cons b bs => exact List.cons_ne_nil b bs

/-- The refined join's x-binding is nonempty whenever the coarse
    join's is: the cur-side routes through the input envLe's third
    component; the gen-side (Jonas's BindingsNonemptyPreserved gap,
    confirmed twice as NOT derivable from the falls coverage) is
    now CLOSED BY THE JOIN TYPE itself: every written variable is
    bound in every round's join with the unbound | bound type, and
    that binding contains notPresent — nonempty by construction. -/
theorem loopJoinEnv_nonempty {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»}
    (hle : envLe Γ' Γ) :
    ∀ (x : «String»), ∀ t ∈ tyLookup (loopJoinEnv η Γ falls xs) x,
      t ≠ [] → ∃ t' ∈ tyLookup (loopJoinEnv η Γ' falls' xs) x, t' ≠ [] := by
  intro x t ht hne
  rw [loopJoinEnv_eq, tyLookup_append] at ht
  cases hJ : tyLookup (List.filterMap (joinBinding η Γ falls) xs) x with
  | none =>
      rw [hJ] at ht
      -- the fallback: the input envLe's third component gives a
      -- nonempty refined input binding
      obtain ⟨t'', ht'', hne''⟩ := hle.2.2 x t ht hne
      exact loopJoinEnv_nonempty_src (Γ' := Γ') x ⟨t'', ht'', hne''.1⟩
  | some tb =>
      -- x is written (the coarse pair exists) — the refined join
      -- binds x too (joinBinding is ALWAYS some over the writes),
      -- and the refined binding contains notPresent: nonempty by
      -- construction
      have hmem : (x, tb) ∈ List.filterMap (joinBinding η Γ falls) xs :=
        tyLookup_some_mem _ x tb hJ
      have hxs : x ∈ xs := joinBinding_name η Γ falls xs (x, tb) hmem
      have hjb : ∃ t'', joinBinding η Γ' falls' x = some (x, t'') := by
        unfold joinBinding
        exact ⟨_, rfl⟩
      obtain ⟨t'', hjb⟩ := hjb
      have hpair' : (x, t'') ∈ List.filterMap (joinBinding η Γ' falls') xs :=
        List.mem_filterMap.mpr ⟨x, hxs, hjb⟩
      have hne' : tyLookup (List.filterMap (joinBinding η Γ' falls') xs) x ≠ none :=
        tyLookup_mem_some _ x t'' hpair'
      cases hlook : tyLookup (loopJoinEnv η Γ' falls' xs) x with
      | none =>
          have hjoin : tyLookup
              (List.filterMap (joinBinding η Γ' falls') xs ++ Γ') x = none := by
            rw [← loopJoinEnv_eq]
            exact hlook
          rw [tyLookup_append] at hjoin
          cases hfm : tyLookup (List.filterMap (joinBinding η Γ' falls') xs) x with
          | none => exact absurd hfm hne'
          | some tv =>
              rw [hfm] at hjoin
              simp at hjoin
      | some t' =>
          have hmem' : (x, t') ∈ List.filterMap (joinBinding η Γ' falls') xs := by
            have hjoin : tyLookup
                (List.filterMap (joinBinding η Γ' falls') xs ++ Γ') x = some t' := by
              rw [← loopJoinEnv_eq]
              exact hlook
            rw [tyLookup_append] at hjoin
            cases hfm : tyLookup (List.filterMap (joinBinding η Γ' falls') xs) x with
            | none => exact absurd hfm hne'
            | some tv =>
                rw [hfm] at hjoin
                simp only [Option.orElse] at hjoin
                rw [← Option.some.inj hjoin]
                exact tyLookup_some_mem _ x tv hfm
          have hnp : VTy.notPresent ∈ t' := by
            have hshape := joinBinding_shape' η Γ' falls' xs x t' hmem'
            rw [hshape]
            exact (mem_eraseDups _ _).mpr (List.mem_cons_self ..)
          refine ⟨t', mem_option_of_eq rfl, ?_⟩
          cases t' with
          | nil => exact absurd hnp (by simp)
          | cons b bs => exact List.cons_ne_nil b bs

/-- The join's FULL envLe: all three components. With the
    notPresent (unbound | bound) join, component 1 holds by
    construction (both sides bind exactly the written vars), and
    component 3 (the nonempty recovery with tyLe) holds under
    TsPreserved: the recovered refined binding is the one whose
    every atom is covered by component 2 (the lookup is a single
    binding, so the covered target IS the coarse binding). This
    supersedes the relaxed envLeR for the full-specLe layer. -/
theorem loopJoinEnv_envLe_full {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»}
    (hle : envLe Γ' Γ)
    (hcovΓ : envCov η Γ' Γ)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    envLe (loopJoinEnv η Γ' falls' xs) (loopJoinEnv η Γ falls xs) := by
  have hc12 := loopJoinEnv_envLe (xs := xs) hle hcovΓ hcov
  refine ⟨hc12.1, hc12.2, ?_⟩
  intro x t ht hne
  obtain ⟨t', ht', hne'⟩ := loopJoinEnv_nonempty hle x t ht hne
  obtain ⟨t2, ht2, hty⟩ := hc12.2 x t' ht'
  have hopt : tyLookup (loopJoinEnv η Γ falls xs) x = some t := mem_option_eq ht
  have hopt2 : tyLookup (loopJoinEnv η Γ falls xs) x = some t2 := mem_option_eq ht2
  have hteq : t2 = t := Option.some.inj (hopt2.symm.trans hopt)
  exact ⟨t', ht', hne', hteq ▸ hty⟩

/-- The join's full worldLe: the per-round step as a full world
    relation. This is the worldLe upgrade of loopJoin_worldLeR —
    under the full envLe of the inputs, the falls' envCov coverage,
    and TsPreserved (the binding-collection preservation), the
    joined worlds are related by the FULL worldLe. -/
theorem loopJoin_worldLe {η : HeapCallableTy} {w' w : World}
    {falls' falls : Worlds} {xs : List «String»}
    (hw : worldLe w' w)
    (hη : w'.η = η)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    worldLe { w' with Γ := loopJoinEnv η w'.Γ falls' xs }
            { w with Γ := loopJoinEnv η w.Γ falls xs } := by
  obtain ⟨hηw, hΓ, hσ, hcovΓ, hcovσ⟩ := hw
  refine ⟨hηw, ?_, hσ, ?_, hcovσ⟩
  · exact loopJoinEnv_envLe_full (Γ' := w'.Γ) (Γ := w.Γ) hΓ (hη ▸ hcovΓ) hcov
  · show envCov w'.η (loopJoinEnv η w'.Γ falls' xs)
        (loopJoinEnv η w.Γ falls xs)
    rw [hη]
    exact loopJoinEnv_envCov (Γ' := w'.Γ) (Γ := w.Γ) (hη ▸ hcovΓ) hcov

/-- The join is monotone under the relaxed relation (the per-round
    step of the user's induction): a refined binding below a coarse
    binding, plus the falls' coverage, gives the refined JOIN below
    the coarse JOIN — unbound staying unbound is vacuously fine. -/
theorem loopJoinEnv_envLeR {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {falls' falls : Worlds} {xs : List «String»}
    (hcovΓ : envCov η Γ' Γ)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    envLeR (loopJoinEnv η Γ' falls' xs) (loopJoinEnv η Γ falls xs) :=
  fun x t' ht' =>
    loopJoinEnv_envLe_le (Γ' := Γ') (Γ := Γ)
      (falls' := falls') (falls := falls) (xs := xs) hcovΓ hcov x t' ht' 


/- ## The iteration's relaxed covariance (the compositional form).

    Under the body's and the tail's relaxed covariance (the two
    body-level obligations, precisely named), the fixed-point
    iteration is relaxed-covariant at every fuel. The same-phase
    sub-cases (both exit / both recurse) are proven; the MIXED
    sub-cases (one side exits while the other recurses) need the
    recursion's domination by the eventual exit — the fuel
    sufficiency, i.e. the transfer/sourcing obligations. -/

/-- The join's full relaxed worldLe: the per-round step as a world
    relation (needs the falls' coverage at the worldLe level).
    NOTE: the statement is now PROVEN, with the eta mismatch fixed
    (it was introduced broken at 765cab1): the join's eta is pinned
    by an explicit equation, and the falls' coverage is taken at
    the envCov level (the falls share the world's eta in the
    intended usage — they come from checkSeq of the same world).
    With the notPresent join the full envLe holds at every round,
    so the relaxed layer is likely superseded by worldLe + full
    envLe — but this form is proven as-is. -/
theorem loopJoin_worldLeR {η : HeapCallableTy} {w' w : World}
    {falls' falls : Worlds} {xs : List «String»}
    (hw : worldLeR w' w)
    (hη : w'.η = η)
    (hcov : ∀ v' ∈ falls', ∃ u ∈ falls, envCov η v'.Γ u.Γ) :
    worldLeR { w' with Γ := loopJoinEnv η w'.Γ falls' xs }
            { w with Γ := loopJoinEnv η w.Γ falls xs } := by
  obtain ⟨hηw, hΓ, hσ, hcovΓ, hcovσ⟩ := hw
  refine ⟨hηw, ?_, hσ, ?_, hcovσ⟩
  · exact loopJoinEnv_envLeR (η := η) (xs := xs) (hη ▸ hcovΓ) hcov
  · show envCov w'.η (loopJoinEnv η w'.Γ falls' xs)
        (loopJoinEnv η w.Γ falls xs)
    rw [hη]
    exact loopJoinEnv_envCov (Γ' := w'.Γ) (Γ := w.Γ) (hη ▸ hcovΓ) hcov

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