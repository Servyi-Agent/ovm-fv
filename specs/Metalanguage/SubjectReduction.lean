import Metalanguage.Grammar
import Metalanguage.Semantics
import Metalanguage.Typecheck

/- # Subject reduction: fstep preserves typing.

    A frame TYPES AS P: `checkSeq` of its remaining instructions,
    started from the canonically-abstracted runtime stack (values →
    singleton slots; at most one parked completion → the pending
    field, or an anticipated one when a callee sits directly above),
    falls through to an eval stack of shape P — or exits via kRet.
    Each machine step preserves the judgment.

    FLAT LATTICE REWORK: completions are no longer stack atoms. The
    runtime eval stack is split into (σ, pending) by splitStack; the
    parked completion is the machine's self-test idiom territory.
    The proof layer is being re-proven on the simpler lattice — the
    arms are the same, the normalization lemmas are gone. -/

/- Runtime-value <-> static-type agreement is definitional: -/

/- ## The frame <-> world bridge (direct: one eval stack)

    Completions are ordinary values; the abstraction of eval is the
    pointwise singleton map (typeOfV is completion-aware), and Γ
    maps likewise. No splitStack, no pending field: the slot's type
    gives its position and kind. -/

def isCompl : JSValue → Bool
  | .compl _ _ => Bool.true
  | _ => Bool.false

def envTyOf (η : HeapCallableTy) : Env → TyEnv := fun env =>
  env.map (fun (n, v) => (n, [normalizeAtom η (typeOfV v)]))

theorem envTyOf_lookup (η : HeapCallableTy) (env : Env) (x : «String») :
    (lookup env x).map
        (fun v => [normalizeAtom η (typeOfV v)])
      = tyLookup (envTyOf η env) x := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨n, v⟩ := hd
      by_cases h : n == x
      · simp [lookup, tyLookup, envTyOf, h]
      · simp [lookup, tyLookup, envTyOf, h, ih]

theorem envTyOf_cons (η : HeapCallableTy) (n : «String») (v : JSValue)
    (env : Env) :
    envTyOf η ((n, v) :: env)
      = (n, [normalizeAtom η (typeOfV v)]) :: envTyOf η env := rfl

/-- Normalization kills exactly the exact-object singletons; it is
    idempotent and never re-introduces one. -/
theorem normalizeAtom_idem (η : HeapCallableTy) :
    ∀ (a : VTy), normalizeAtom η (normalizeAtom η a) = normalizeAtom η a
  | .isValue (.obj l) => rfl
  | .isValue .undefined => rfl
  | .isValue .null => rfl
  | .isValue (.boolean _) => rfl
  | .isValue (.number _) => rfl
  | .isValue (.str _) => rfl
  | .isValue (.listV _) => rfl
  | .isValue (.descV _) => rfl
  | .isValue (.compl _ _) => rfl
  | .complN p => by
      have ih := normalizeAtom_idem η p
      simp only [normalizeAtom, ih]
  | .complT => rfl
  | .anyValue _ => rfl
  | .desc _ => rfl
  | .notPresent => rfl

theorem normalizeAtom_notObj (η : HeapCallableTy) :
    ∀ (a : VTy) (l : Nat), normalizeAtom η a ≠ .isValue (.obj l)
  | .isValue (.obj l') => by intro l h; simp [normalizeAtom] at h
  | .isValue .undefined => by intro l h; simp [normalizeAtom] at h
  | .isValue .null => by intro l h; simp [normalizeAtom] at h
  | .isValue (.boolean _) => by intro l h; simp [normalizeAtom] at h
  | .isValue (.number _) => by intro l h; simp [normalizeAtom] at h
  | .isValue (.str _) => by intro l h; simp [normalizeAtom] at h
  | .isValue (.listV _) => by intro l h; simp [normalizeAtom] at h
  | .isValue (.descV _) => by intro l h; simp [normalizeAtom] at h
  | .isValue (.compl _ _) => by intro l h; simp [normalizeAtom] at h
  | .complN p => by
      intro l h
      simp only [normalizeAtom] at h
      cases hp : normalizeAtom η p with
      | isValue v =>
          rw [hp] at h
          cases v with
          | obj l' => simp at h
          | undefined | null | boolean _ | number _ | str _ | listV _
            | descV _ | compl _ _ => simp at h
      | complN q | complT | anyValue _ | desc _ | notPresent =>
          rw [hp] at h
          simp at h
  | .complT => by intro l h; simp [normalizeAtom] at h
  | .anyValue _ => by intro l h; simp [normalizeAtom] at h
  | .desc _ => by intro l h; simp [normalizeAtom] at h
  | .notPresent => by intro l h; simp [normalizeAtom] at h

/-- THE ABSTRACTION FUNCTION: value frame → type-machine state
    (the canonical singleton map — the bridge, named; implicit in
    frameTyped). -/
def frameWorld (η : HeapCallableTy) (f : Fr) : World :=
  { η := η, Γ := envTyOf η f.env,
    σ := f.eval.map (fun v => [normalizeAtom η (typeOfV v)]) }

/- ## The anticipated completion.

    After kCall / kIMeth fire, the caller's instructions are
    `kTest :: kIte [kRet] [kUnwrap] :: rest` and the completion it
    will test does not exist yet: it is INSIDE the callee frame
    above, and will be delivered INTO the caller's pending. The
    judgment anticipates BOTH deliveries — a normal payload TYPED
    by the callee's destiny, and a throw. Each delivery must check;
    the throw side exits at the self-test's kRet (exempt), the
    normal side continues through kUnwrap. -/

def selfTestHead : List Instr → Bool
  | .kTest :: .kIte [.kRet] [.kUnwrap] :: _ => Bool.true
  | _ => Bool.false

/- ## Frame and state typing -/

/-- The frame's check at a GIVEN top-slot type (the anticipation:
    the completion a callee above will deliver onto this stack). -/
def frameChecksAt (sigs : SigTable) (η : HeapCallableTy) (f : Fr)
    (top : Ty) : Prop :=
  match checkSeq sigs (sigRetTy sigs f.ret)
    { η := η, Γ := envTyOf η f.env,
      σ := top :: f.eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
      f.stmts with
  | .flows fb => partialTerminal fb = Bool.true  -- no path falls off the end
  | _ => False

/-- The frame's check as it stands. -/
def frameChecks (sigs : SigTable) (η : HeapCallableTy) (f : Fr) : Prop :=
  match checkSeq sigs (sigRetTy sigs f.ret) (frameWorld η f) f.stmts with
  | .flows fb => partialTerminal fb = Bool.true  -- no path falls off the end
  | _ => False

def frameOk (sigs : SigTable) (η : HeapCallableTy)
    (above : Option «String») (f : Fr) : Prop :=
  -- a frame under a callee MUST be waiting at the self-test idiom:
  -- the delivery assumption of kRet
  (above.isNone ∨ selfTestHead f.stmts = Bool.true)
    ∧ (match above with
       | some n => ∀ c ∈ sigCompls sigs n,
           frameChecksAt sigs η f (complTy [c])
       | none => frameChecks sigs η f)

/-- Each frame is checked at its own destiny (its AO's declared
    return type), anticipating a delivery TYPED by the frame directly
    above. -/
def framesOkFrom (η : HeapCallableTy) :
    SigTable → Option «String» → List Fr → Prop
  | _, _, [] => True
  | sigs, above, f :: fs =>
      frameOk sigs η above f
        ∧ framesOkFrom η sigs f.ret fs

def framesOk (sigs : SigTable) (η : HeapCallableTy)
    (fs : List Fr) : Prop :=
  framesOkFrom η sigs none fs

-- Object references reachable from a value (completions carry
-- payloads; descriptors and lists carry values).
mutual
def locsList : List JSValue → List Nat
  | [] => []
  | v :: vs => locsOf v ++ locsList vs
termination_by vs => sizeOf vs
decreasing_by all_goals simp_wf <;> omega

def locsOf : JSValue → List Nat
  | .obj l => [l]
  | .compl _ v => locsOf v
  | .descV (.mk (some v) _ (some g) (some s) _ _) =>
      locsOf v ++ [g, s]
  | .descV (.mk (some v) _ _ (some s) _ _) => locsOf v ++ [s]
  | .descV (.mk (some v) _ (some g) _ _ _) => locsOf v ++ [g]
  | .descV (.mk (some v) _ _ _ _ _) => locsOf v
  | .descV (.mk none _ (some g) (some s) _ _) => [g, s]
  | .descV (.mk none _ _ (some s) _ _) => [s]
  | .descV (.mk none _ (some g) _ _ _) => [g]
  | .descV _ => []
  | .listV vs => locsList vs
  | _ => []
termination_by v => sizeOf v
decreasing_by all_goals simp_wf <;> omega
end

theorem locsOf_compl (b : Bool) (v : JSValue) :
    locsOf (.compl b v) = locsOf v := by rw [locsOf]

/- References out of an allocated object: property descriptor
    payloads. -/
def objRefs (o : JsObj) : List Nat :=
  o.props.flatMap (fun (_, d) => locsOf (JSValue.descV d))

def descriptorComplete : Descriptor → Prop
  | .mk value writable getter setter enumerable configurable =>
      ((value.isSome ∧ writable.isSome ∧ enumerable.isSome ∧ configurable.isSome)
        ∧ getter.isNone ∧ setter.isNone)
      ∨ ((getter.isSome ∧ setter.isSome ∧ enumerable.isSome ∧ configurable.isSome)
        ∧ value.isNone ∧ writable.isNone)

/-- Heap agreement over a BOUNDED region [0, n) — the region grows
    with allocation, so no separate nextLoc conjunct is needed. -/
def heapOk (heap : Heap) (n : Nat) : List Fr → Prop
  | [] =>
      (∀ l < n, ∀ o, heap l = some o →
          ((objRefs o).all (fun r => r < n ∧ (heap r).isSome)
            ∧ ∀ p, o.proto = some p → p < n ∧ (heap p).isSome)
          ∧ ∀ d ∈ o.props.map Prod.snd, descriptorComplete d)
      ∧ ∀ l, n ≤ l → heap l = none
  | f :: fs =>
      (∀ l ∈ (f.eval.flatMap locsOf ++ (f.env.map Prod.snd).flatMap locsOf),
        l < n ∧ (heap l).isSome)
      ∧ heapOk heap n fs

/- ## Heap typing (store typing) -/

structure HeapObjTy where
  kind : Kind
  callable : Bool

abbrev HeapTy := Nat → HeapObjTy

def kindCallable : Kind → Bool
  | .builtin _ _ => Bool.true
  | _ => Bool.false

def heapCallableTy (ht : HeapTy) : HeapCallableTy :=
  fun loc => (ht loc).callable

def runtimeCallable (heap : Heap) : HeapCallableTy :=
  fun loc =>
    match heap loc with
    | some o => kindCallable o.kind
    | none => Bool.false

def objConsistent (k : Kind) (o : JsObj) : Bool :=
  match k, o.kind with
  | .ordinary, .ordinary => Bool.true
  | .string _, .string _ => Bool.true
  | .builtin _ _, .builtin _ _ => Bool.true
  | _, _ => Bool.false

def heapTyOk (heap : Heap) (ht : HeapTy) (n : Nat) : Prop :=
  ∀ l < n, ∀ o, heap l = some o →
    objConsistent (ht l).kind o = Bool.true
      ∧ (ht l).callable = kindCallable o.kind
      ∧ (∀ p, o.proto = some p →
          p < n ∧ (heap p).isSome = Bool.true
            ∧ (ht p).kind = .ordinary)
      ∧ ∀ d ∈ o.props.map Prod.snd, descriptorComplete d

def heapCallabilityOk (heap : Heap) (η : HeapCallableTy) : Prop :=
  ∀ l, η l = runtimeCallable heap l

/- The machine's return type is the BOTTOM frame's destiny (stable:
    only that frame popping turns the state into fdone). -/
def machineRet (sigs : SigTable) (fs : List Fr) : Ty :=
  match fs.getLast? with
  | some f => sigRetTy sigs f.ret
  | none => [.anyValue .undef]

/- ## State typing, indexed by the machine's answer type r.

    fell is ILL-TYPED: with this definition, preservation alone
    already implies progress. -/

mutual
def exprLocs : Expr → List Nat
  | .const v => locsOf v
  | .isObject e | .isNotObject e | .isNotUndefined e | .hasCall e
  | .hasCtor e | .isU e | .isBoolVal _ e | .isStrVal _ e
  | .isNullOrUnd e | .isNull e | .isType _ e | .hasField _ e
  | .ifield _ e | .isNormalC e | .isThrowC e | .isCompletion e
  | .complValue e | .completionOf e => exprLocs e
  | .imeth _ recv args => exprLocs recv ++ exprLocsList args
  | .call _ args => exprLocsList args
  | .listE es => exprLocsList es
  | .nv _ | .nat _ | .varNotPresent _ => []
  termination_by e => sizeOf e
  decreasing_by all_goals simp_wf <;> omega

def exprLocsList : List Expr → List Nat
  | [] => []
  | e :: es => exprLocs e ++ exprLocsList es
  termination_by es => sizeOf es
  decreasing_by all_goals simp_wf <;> omega
end

mutual
def instrLocs : Instr → List Nat
  | .kEval e => exprLocs e
  | .kForBody _ vs body => vs.flatMap locsOf ++ instrsLocs body
  | .kForStart _ body => instrsLocs body
  | .kIte t e => instrsLocs t ++ instrsLocs e
  | .kRepeatWhile c body | .kRepeatTest c body => exprLocs c ++ instrsLocs body
  | _ => []
  termination_by i => sizeOf i
  decreasing_by all_goals simp_wf <;> omega

def instrsLocs : List Instr → List Nat
  | [] => []
  | i :: rest => instrLocs i ++ instrsLocs rest
  termination_by is => sizeOf is
  decreasing_by all_goals simp_wf <;> omega
end

def exprWf (heap : Heap) (nl : Nat) (e : Expr) : Prop :=
  ∀ l ∈ exprLocs e, l < nl ∧ (heap l).isSome = Bool.true

def instrWf (heap : Heap) (nl : Nat) (i : Instr) : Prop :=
  ∀ l ∈ instrLocs i, l < nl ∧ (heap l).isSome = Bool.true

def instrsWf (heap : Heap) (nl : Nat) : List Instr → Prop
  | [] => True
  | i :: rest => instrWf heap nl i ∧ instrsWf heap nl rest

theorem instrsLocs_append (l₁ l₂ : List Instr) :
    instrsLocs (l₁ ++ l₂) = instrsLocs l₁ ++ instrsLocs l₂ := by
  induction l₁ with
  | nil => simp [instrsLocs]
  | cons i tl ih =>
      simp only [List.cons_append, instrsLocs, ih, List.append_assoc]

theorem instrWf_mem {heap : Heap} {nl : Nat} {i : Instr}
    (h : instrWf heap nl i) (l : Nat) (hl : l ∈ instrLocs i) :
    l < nl ∧ (heap l).isSome = Bool.true := h l hl

theorem instrsWf_iff_locs {heap : Heap} {nl : Nat} :
    ∀ (ls : List Instr),
      instrsWf heap nl ls ↔ ∀ l ∈ instrsLocs ls, l < nl ∧ (heap l).isSome = Bool.true := by
  intro ls
  induction ls with
  | nil => simp [instrsWf, instrsLocs]
  | cons i tl ih =>
      constructor
      · intro h l hl
        simp only [instrsLocs, List.mem_append] at hl
        rcases hl with hl' | hl'
        · exact h.1 l hl'
        · exact ih.mp h.2 l hl'
      · intro h
        constructor
        · intro l hl; exact h l (by
            simp only [instrsLocs, List.mem_append]; exact Or.inl hl)
        · exact ih.mpr (fun l hl => h l (by
            simp only [instrsLocs, List.mem_append]; exact Or.inr hl))

theorem instrsWf_append_intro {heap : Heap} {nl : Nat} : ∀ (l₁ l₂ : List Instr),
    instrsWf heap nl l₁ → instrsWf heap nl l₂ → instrsWf heap nl (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ h₂; exact h₂
  | cons i tl ih => intro l₂ h₁ h₂; exact ⟨h₁.1, ih l₂ h₁.2 h₂⟩

theorem instrWf_kIte_elim {heap : Heap} {nl : Nat} {t e : List Instr}
    (h : instrWf heap nl (.kIte t e)) :
    instrsWf heap nl t ∧ instrsWf heap nl e := by
  constructor
  · rw [instrsWf_iff_locs]
    intro l hl
    exact h l (by
      simp only [instrLocs, instrsLocs_append, List.mem_append]
      exact Or.inl hl)
  · rw [instrsWf_iff_locs]
    intro l hl
    exact h l (by
      simp only [instrLocs, instrsLocs_append, List.mem_append]
      exact Or.inr hl)

theorem instrWf_kEval_elim {heap : Heap} {nl : Nat} {e : Expr}
    (h : instrWf heap nl (.kEval e)) : exprWf heap nl e := by
  intro l hl
  exact h l (by simp [instrLocs, hl])

theorem instrWf_kRepeatWhile_elim {heap : Heap} {nl : Nat}
    {c : Expr} {body : List Instr}
    (h : instrWf heap nl (.kRepeatWhile c body)) :
    exprWf heap nl c ∧ instrsWf heap nl body := by
  constructor
  · intro l hl; exact h l (by
      simp only [instrLocs, List.mem_append]; exact Or.inl hl)
  · rw [instrsWf_iff_locs]
    intro l hl; exact h l (by
      simp only [instrLocs, List.mem_append]; exact Or.inr hl)

theorem instrWf_kRepeatTest_elim {heap : Heap} {nl : Nat}
    {c : Expr} {body : List Instr}
    (h : instrWf heap nl (.kRepeatTest c body)) :
    exprWf heap nl c ∧ instrsWf heap nl body := by
  constructor
  · intro l hl; exact h l (by
      simp only [instrLocs, List.mem_append]; exact Or.inl hl)
  · rw [instrsWf_iff_locs]
    intro l hl; exact h l (by
      simp only [instrLocs, List.mem_append]; exact Or.inr hl)

theorem instrWf_kForStart_elim {heap : Heap} {nl : Nat}
    {x : «String»} {body : List Instr}
    (h : instrWf heap nl (.kForStart x body)) :
    instrsWf heap nl body := by
  rw [instrsWf_iff_locs]
  intro l hl; exact h l (by simp [instrLocs, hl])

theorem instrWf_kForBody_elim {heap : Heap} {nl : Nat}
    {x : «String»} {vs : List JSValue} {body : List Instr}
    (h : instrWf heap nl (.kForBody x vs body)) :
    (∀ l ∈ vs.flatMap locsOf, l < nl ∧ (heap l).isSome = Bool.true)
      ∧ instrsWf heap nl body := by
  constructor
  · intro l hl; exact h l (by
      simp only [instrLocs, List.mem_append]; exact Or.inl hl)
  · rw [instrsWf_iff_locs]
    intro l hl; exact h l (by
      simp only [instrLocs, List.mem_append]; exact Or.inr hl)

theorem instrWf_kRepeatWhile_intro {heap : Heap} {nl : Nat}
    {c : Expr} {body : List Instr}
    (hc : exprWf heap nl c) (hb : instrsWf heap nl body) :
    instrWf heap nl (.kRepeatWhile c body) := by
  intro l hl
  simp only [instrLocs, List.mem_append] at hl
  rcases hl with hl | hl
  · exact hc l hl
  · exact (instrsWf_iff_locs body).mp hb l hl

theorem instrWf_kRepeatTest_intro {heap : Heap} {nl : Nat}
    {c : Expr} {body : List Instr}
    (hc : exprWf heap nl c) (hb : instrsWf heap nl body) :
    instrWf heap nl (.kRepeatTest c body) := by
  intro l hl
  simp only [instrLocs, List.mem_append] at hl
  rcases hl with hl | hl
  · exact hc l hl
  · exact (instrsWf_iff_locs body).mp hb l hl

theorem instrWf_kForStart_intro {heap : Heap} {nl : Nat}
    {x : «String»} {body : List Instr}
    (hb : instrsWf heap nl body) :
    instrWf heap nl (.kForStart x body) := by
  intro l hl
  simp only [instrLocs] at hl
  exact (instrsWf_iff_locs body).mp hb l hl

theorem instrWf_kForBody_intro {heap : Heap} {nl : Nat}
    {x : «String»} {vs : List JSValue} {body : List Instr}
    (hvs : ∀ l ∈ vs.flatMap locsOf,
      l < nl ∧ (heap l).isSome = Bool.true)
    (hb : instrsWf heap nl body) :
    instrWf heap nl (.kForBody x vs body) := by
  intro l hl
  simp only [instrLocs, List.mem_append] at hl
  rcases hl with hl | hl
  · exact hvs l hl
  · exact (instrsWf_iff_locs body).mp hb l hl

theorem instrsWf_tail {heap : Heap} {nl : Nat} {i : Instr} {rest : List Instr}
    (h : instrsWf heap nl (i :: rest)) : instrsWf heap nl rest := h.2

def framesWf (heap : Heap) (nl : Nat) : List Fr → Prop
  | [] => True
  | f :: fs => instrsWf heap nl f.stmts ∧ framesWf heap nl fs

def stateOk (sigs : SigTable) (r : Ty) (m : FM) : Prop :=
  match m with
  | .frames fs heap nl =>
      fs.isEmpty = Bool.false
      ∧ heapOk heap nl fs
      ∧ (∃ ht, heapTyOk heap ht nl
          ∧ framesOk sigs (runtimeCallable heap) fs)
      ∧ machineRet sigs fs = r
      ∧ framesWf heap nl fs
  | .fdone v _ _ _ _ =>
      -- the final completion: complN payload ⊑ r, or complT
      match v with
      | .compl Bool.false pv => tmoves [typeOfV pv] r = Bool.true
      | .compl Bool.true _ => Bool.true
      | _ => False
  | .fell _ _ _ _ => False

/- Registry coverage (existence): every name the checker may call is
    answered by the registry (Get and Call are registry-backed -
    7.3.2 / 7.3.13 - and the nativeOps stub is gone); the MOP-Get
    dispatch target exists. -/
def closedRegistry (sigs : SigTable) (reg : AOReg) : Prop :=
  (∀ n _ps _ret, sigFind sigs n = some (_ps, _ret) →
      (findAO reg n).isSome = Bool.true)
  ∧ (findAO reg "OrdinaryGet").isSome = Bool.true

/- ## Registry certification

    kCall pushes the callee's compiled body with a fresh env made from
    the ACTUAL argument values. Nothing about the caller can make that
    frame well-typed, so subject reduction is relative to a registry
    certified at every argument typing that satisfies the signature. -/

/-- The certificate a registry entry carries at a given argument
    typing. -/
def certifies (sigs : SigTable) (η : HeapCallableTy) (name : «String»)
    (ps : List «String»)
    (ts : List Ty) (prog : Prog) : Prop :=
  match checkSeq sigs (sigRetTy sigs name)
      { η := η, Γ := zipTy ps ts, σ := []} (compileSteps prog) with
  | .flows fb =>
      partialTerminal fb = Bool.true
        ∧ (fb.throws = Bool.true → complCanThrow (sigCompls sigs name) = Bool.true)
  | _ => False

theorem certifies_flows_elim {sigs : SigTable} {η : HeapCallableTy}
    {name : «String»}
    {ps : List «String»} {ts : List Ty} {prog : Prog}
    (h : certifies sigs η name ps ts prog) :
    ∃ fb, checkSeq sigs (sigRetTy sigs name)
        { η := η, Γ := zipTy ps ts, σ := []} (compileSteps prog)
        = TCResult.flows fb ∧ partialTerminal fb = Bool.true
        ∧ (fb.throws = Bool.true
            → complCanThrow (sigCompls sigs name) = Bool.true) := by
  cases hb : checkSeq sigs (sigRetTy sigs name)
      { η := η, Γ := zipTy ps ts, σ := []} (compileSteps prog) with
  | flows fb =>
      simp only [certifies] at h
      rw [hb] at h
      exact ⟨fb, rfl, h.1, h.2⟩
  | reject s w =>
      simp only [certifies] at h
      rw [hb] at h
      exact False.elim h

def registryCertified (sigs : SigTable) (reg : AOReg) : Prop :=
  ∀ name ps prog, (name, (ps, prog)) ∈ reg →
    (∀ (heap : Heap) (nl : Nat), instrsWf heap nl (compileSteps prog)) ∧
    -- the certificate is at every PREFIX typing that the checker may
    -- pass: kCall accepts an n+1-parameter callee called with n
    -- arguments (the optional trailing parameter stays unbound), so
    -- the argument typing covers a prefix of the declared parameters.
    -- It holds at EVERY heap-callability η: the callee frame's own
    -- check runs at the caller's runtime η.
    ∀ η ts, ts.length ≤ (sigParams sigs name).length →
      leTy ts ((sigParams sigs name).take ts.length) →
      certifies sigs η name ps ts prog

/- ## The target statement (proof in progress, bottom-up):

    theorem type_safety (sigs : SigTable) (reg : AOReg)
        (hreg : registryCertified sigs reg)
        (hcover : closedRegistry sigs reg)
        (r : Ty) (m : FM) (h : stateOk sigs r m) :
        stateOk sigs r (fstep reg m)

    Preservation alone suffices: fell is ill-typed in stateOk.
    Per-arm plan (re-proofs on the flat lattice, in git history on
    the old STy at c269325): kEval_const/nat/nv, kPop, kSet,
    kPrim1_pWrapC/pThrowC, kUnwrap, kCall, kRet_bottom, kTest,
    kTestT, then the refinement family (kEval of tests — meetTy
    consumers — kIte, kMkList, kNewSlot, loops). -/

/- ## Proof layer (flat lattice): in progress. -/

/- ## Proof layer I: the flat refinement order -/

/-- Pointwise refinement of flat types: every atom below some atom. -/
def tyLe (t u : Ty) : Prop := tmoves t u = Bool.true

/- ## Proof layer I': the refinement relations, strengthened.

    Plain ∃-atom covariance admits refined EMPTY slots/bindings
    ([] ⊑ anything vacuously) - and an empty binding makes the
    refined split reject (meetTy [] T = []) while the coarse is
    terminal. Three components close exactly those holes:
      - atom covariance (∀-∃),
      - lookup EXISTENCE preservation (no refined-only unbounds),
      - coarse-nonempty → refined-nonempty (no refined bottoms). -/

/-- Slot refinement: atom covariance + no refined bottom slot
    (a nonempty coarse slot keeps a nonempty refined slot). -/
def slotLe (t' t : Ty) : Prop :=
  tyLe t' t ∧ (t ≠ [] → t' ≠ [])

/-- Pointwise refinement of type environments. -/
def envLe (Γ' Γ : TyEnv) : Prop :=
  (∀ (x : «String»), (tyLookup Γ' x).isSome = (tyLookup Γ x).isSome)
  ∧ (∀ (x : «String»), ∀ t' ∈ tyLookup Γ' x, ∃ t ∈ tyLookup Γ x, tyLe t' t)
  ∧ (∀ (x : «String»), ∀ t ∈ tyLookup Γ x, t ≠ [] →
       ∃ t' ∈ tyLookup Γ' x, t' ≠ [] ∧ tyLe t' t)

def stackLe : List Ty → List Ty → Prop
  | [], [] => True
  | t' :: σ', t :: σ => slotLe t' t ∧ stackLe σ' σ
  | _, _ => False

/- ## Decider agreement (the specialization subspace).

    The fused-predicate deciders (predDecide, total) are verdict
    functions on atoms; a REFINED atom may decide differently than
    its coarse cover (a data descriptor singleton under the any-desc
    class; a heap-callable exact object under the non-callable
    object class). The specialization induction therefore lives in
    the subspace where refined atoms have covers with the SAME
    verdicts — carried pointwise through Γ and σ, and recursively
    through completion payloads (a delivered complN singleton must
    stay coverable after kUnwrap extracts its payload). -/
def decAgree (η : HeapCallableTy) (a' a : VTy) : Prop :=
  ∀ (f : «String») (dec : VTy → Bool),
    predDecide η f = some dec → dec a' = dec a

/-- Atom coverage: refinement + verdict agreement + (for normal
    completions) payload coverage. -/
def atomCov (η : HeapCallableTy) (a' a : VTy) : Prop :=
  tmovesV a' a = Bool.true
    ∧ decAgree η a' a
    ∧ match a', a with
      | .complN p', .complN p => atomCov η p' p
      | _, _ => True

/-- Slot coverage: every refined atom covered. -/
def tyCov (η : HeapCallableTy) (t' t : Ty) : Prop :=
  ∀ a' ∈ t', ∃ a ∈ t, atomCov η a' a

/-- Pointwise stack coverage. -/
def stackCov : HeapCallableTy → List Ty → List Ty → Prop
  | _, [], [] => True
  | η, t' :: σ', t :: σ => tyCov η t' t ∧ stackCov η σ' σ
  | _, _, _ => False

/-- Environment coverage (per binding, through lookups). -/
def envCov (η : HeapCallableTy) (Γ' Γ : TyEnv) : Prop :=
  ∀ (x : «String») (t' : Ty), tyLookup Γ' x = some t' →
    ∃ t, tyLookup Γ x = some t ∧ tyCov η t' t

def worldLe (w' w : World) : Prop :=
  w'.η = w.η ∧ envLe w'.Γ w.Γ ∧ stackLe w'.σ w.σ
    ∧ envCov w'.η w'.Γ w.Γ ∧ stackCov w'.η w'.σ w.σ

/-- Subtyping is a preorder on the flat lattice (the atom grid is
    essentially discrete: identity, singleton-into-class, and
    desc-into-anyValue-desc). -/
theorem tmovesV_refl : ∀ (a : VTy), tmovesV a a = Bool.true
  | .complN p => tmovesV_refl p
  | .complT => rfl
  | .anyValue c => by simp [tmovesV]
  | .isValue v => by simp [tmovesV]
  | .desc fs => decide_eq_true (rfl : fs = fs)
  | .notPresent => rfl
termination_by a => sizeOf a
decreasing_by all_goals simp_wf <;> omega

theorem tmoves_refl (t : Ty) : tyLe t t := by
  unfold tyLe tmoves
  simp only [List.all_eq_true]
  intro a ha
  exact List.any_eq_true.mpr ⟨a, ha, tmovesV_refl a⟩

theorem tmovesV_trans {a b c : VTy}
    (h₁ : tmovesV a b = Bool.true) (h₂ : tmovesV b c = Bool.true) :
    tmovesV a c = Bool.true := by
  induction a generalizing b c with
  | complN p ih =>
      cases b with
      | complN q =>
          cases c with
          | complN s => simp only [tmovesV]; exact ih h₁ h₂
          | complT | anyValue _ | isValue _ | desc _ | notPresent => simp [tmovesV] at h₂
      | complT | anyValue _ | isValue _ | desc _ | notPresent => simp [tmovesV] at h₁
  | complT =>
      cases b with
      | complT =>
          cases c with
          | complT => rfl
          | complN _ | anyValue _ | isValue _ | desc _ | notPresent => simp [tmovesV] at h₂
      | complN _ | anyValue _ | isValue _ | desc _ | notPresent => simp [tmovesV] at h₁
  | anyValue ca =>
      cases b with
      | anyValue cb =>
          cases c with
          | anyValue cc =>
              simp only [tmovesV] at h₁ h₂ ⊢
              exact decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂))
          | complN _ | complT | isValue _ | desc _ | notPresent => simp [tmovesV] at h₂
      | complN _ | complT | isValue _ | desc _ | notPresent => simp [tmovesV] at h₁
  | isValue va =>
      cases b with
      | isValue vb =>
          cases c with
          | isValue vc =>
              simp only [tmovesV, beq_iff_eq] at h₁ h₂ ⊢
              exact h₁.trans h₂
          | anyValue cc =>
              simp only [tmovesV, tagOf, decide_eq_true, beq_iff_eq] at h₁ h₂ ⊢
              rw [h₁, h₂]
          | complN _ | complT | desc _ | notPresent => simp [tmovesV] at h₂
      | anyValue cb =>
          cases c with
          | anyValue cc =>
              cases va <;> cases cb <;> cases cc <;>
                simp_all [tmovesV, tagOf, decide_eq_true]
          | complN _ | complT | isValue _ | desc _ | notPresent =>
              simp [tmovesV] at h₂
      | complN _ | complT | desc _ | notPresent => simp [tmovesV] at h₁
  | desc fa =>
      cases b with
      | desc fb =>
          cases c with
          | desc fc =>
              simp only [tmovesV] at h₁ h₂ ⊢
              exact decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂))
          | anyValue cc =>
              cases cc with
              | desc => simpa only [tmovesV] using h₁
              | undef | null | bool | num | str | obj | list =>
                  exact absurd h₂ (by simp [tmovesV])
          | complN _ | complT | isValue _ | notPresent =>
              simp only [tmovesV] at h₂
              exact Bool.noConfusion h₂
      | anyValue cb =>
          cases cb with
          | desc =>
              cases c with
              | anyValue cc =>
                  cases cc with
                  | desc => simpa only [tmovesV] using h₂
                  | undef | null | bool | num | str | obj | list =>
                      exact absurd h₂ (by simp [tmovesV])
              | complN _ | complT | isValue _ | desc _ | notPresent =>
                  simp only [tmovesV] at h₂
                  exact Bool.noConfusion h₂
          | undef | null | bool | num | str | obj | list =>
              exact absurd h₁ (by simp [tmovesV])
      | complN _ | complT | isValue _ | notPresent =>
          simp only [tmovesV] at h₁
          exact Bool.noConfusion h₁
  | notPresent =>
      cases b with
      | notPresent =>
          cases c with
          | notPresent => rfl
          | complN _ | complT | anyValue _ | isValue _ | desc _ => simp [tmovesV] at h₂
      | complN _ | complT | anyValue _ | isValue _ | desc _ => simp [tmovesV] at h₁

theorem tmoves_trans {t u v : Ty}
    (h₁ : tyLe t u) (h₂ : tyLe u v) : tyLe t v := by
  unfold tyLe tmoves at h₁ h₂ ⊢
  simp only [List.all_eq_true, List.any_eq_true] at *
  intro a ha
  obtain ⟨b, hb, hab⟩ := h₁ a ha
  obtain ⟨c, hc, hbc⟩ := h₂ b hb
  exact ⟨c, hc, tmovesV_trans hab hbc⟩

theorem atomCov_trans {η : HeapCallableTy} {a b c : VTy}
    (h1 : atomCov η a b) (h2 : atomCov η b c) : atomCov η a c := by
  unfold atomCov at h1 h2 ⊢
  obtain ⟨hmv1, hda1, hmatch1⟩ := h1
  obtain ⟨hmv2, hda2, hmatch2⟩ := h2
  refine ⟨tmovesV_trans hmv1 hmv2, ?_, ?_⟩
  · intro f dec hpd
    rw [hda1 f dec hpd, hda2 f dec hpd]
  · cases a with
    | complN p =>
        cases b with
        | complN q =>
            cases c with
            | complN r => exact atomCov_trans hmatch1 hmatch2
            | complT | anyValue _ | isValue _ | desc _ | notPresent =>
                exact True.intro
        | complT | anyValue _ | isValue _ | desc _ | notPresent =>
            exact absurd hmv1 (by simp [tmovesV])
    | complT | anyValue _ | isValue _ | desc _ | notPresent => exact True.intro

theorem tyCov_trans {η : HeapCallableTy} {t u v : Ty}
    (h1 : tyCov η t u) (h2 : tyCov η u v) : tyCov η t v := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h1 a ha
  obtain ⟨c, hc, hbc⟩ := h2 b hb
  exact ⟨c, hc, atomCov_trans hab hbc⟩

theorem stackCov_trans : ∀ {η : HeapCallableTy} {σ1 σ2 σ3 : List Ty},
    stackCov η σ1 σ2 → stackCov η σ2 σ3 → stackCov η σ1 σ3 := by
  intro η σ1 σ2 σ3 h1 h2
  induction σ1 generalizing σ2 σ3 with
  | nil =>
      cases σ2 with
      | nil => cases σ3 with
        | nil => exact True.intro
        | cons t σ => exact h2.elim
      | cons t σ => exact h1.elim
  | cons t1 ts ih =>
      cases σ2 with
      | nil => exact h1.elim
      | cons t2 ts2 =>
          cases σ3 with
          | nil => exact h2.elim
          | cons t3 ts3 =>
              obtain ⟨hc1, hsc1⟩ := h1
              obtain ⟨hc2, hsc2⟩ := h2
              exact ⟨tyCov_trans hc1 hc2, ih hsc1 hsc2⟩

theorem slotLe_trans {t u v : Ty}
    (h1 : slotLe t u) (h2 : slotLe u v) : slotLe t v :=
  ⟨tmoves_trans h1.1 h2.1, by
    intro hne
    exact h1.2 (h2.2 hne)⟩

theorem stackLe_trans : ∀ {σ1 σ2 σ3 : List Ty},
    stackLe σ1 σ2 → stackLe σ2 σ3 → stackLe σ1 σ3 := by
  intro σ1 σ2 σ3 h1 h2
  induction σ1 generalizing σ2 σ3 with
  | nil =>
      cases σ2 with
      | nil => cases σ3 with
        | nil => exact True.intro
        | cons t σ => exact h2.elim
      | cons t σ => exact h1.elim
  | cons t1 ts ih =>
      cases σ2 with
      | nil => exact h1.elim
      | cons t2 ts2 =>
          cases σ3 with
          | nil => exact h2.elim
          | cons t3 ts3 =>
              exact ⟨slotLe_trans h1.1 h2.1, ih h1.2 h2.2⟩

theorem envLe_trans {Γ1 Γ2 Γ3 : TyEnv}
    (h1 : envLe Γ1 Γ2) (h2 : envLe Γ2 Γ3) : envLe Γ1 Γ3 := by
  obtain ⟨his1, hle1, hcov1⟩ := h1
  obtain ⟨his2, hle2, hcov2⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [his1 x, his2 x]
  · intro x t1 ht1
    obtain ⟨t2, ht2, hle⟩ := hle1 x t1 ht1
    obtain ⟨t3, ht3, hle2'⟩ := hle2 x t2 ht2
    exact ⟨t3, ht3, tmoves_trans hle hle2'⟩
  · intro x t3 ht3 hne
    obtain ⟨t2, ht2, hne2, hle2'⟩ := hcov2 x t3 ht3 hne
    obtain ⟨t1, ht1, hne1, hle⟩ := hcov1 x t2 ht2 hne2
    exact ⟨t1, ht1, hne1, tmoves_trans hle hle2'⟩

theorem envCov_trans {η : HeapCallableTy} {Γ1 Γ2 Γ3 : TyEnv}
    (h1 : envCov η Γ1 Γ2) (h2 : envCov η Γ2 Γ3) : envCov η Γ1 Γ3 := by
  intro x t1 ht1
  obtain ⟨t2, ht2, hc1⟩ := h1 x t1 ht1
  obtain ⟨t3, ht3, hc2⟩ := h2 x t2 ht2
  exact ⟨t3, ht3, tyCov_trans hc1 hc2⟩

theorem worldLe_trans {w1 w2 w3 : World}
    (h1 : worldLe w1 w2) (h2 : worldLe w2 w3) : worldLe w1 w3 := by
  obtain ⟨hη, hΓ, hσ, hcovΓ, hcovσ⟩ := h1
  obtain ⟨hη2, hΓ2, hσ2, hcovΓ2, hcovσ2⟩ := h2
  rw [← hη] at hcovΓ2 hcovσ2
  exact ⟨hη.trans hη2, envLe_trans hΓ hΓ2, stackLe_trans hσ hσ2,
    envCov_trans hcovΓ hcovΓ2, stackCov_trans hcovσ hcovσ2⟩

theorem tyLe_of_eq {t u : Ty} (h : t = u) : tyLe t u := by
  rw [h]; exact tmoves_refl u

/- ## Proof layer I'': plumbing for the strengthened relations -/

theorem envLe_refl (Γ : TyEnv) : envLe Γ Γ := by
  refine ⟨fun _ => rfl, fun _ t' ht' => ⟨t', ht', tyLe_of_eq rfl⟩, ?_⟩
  intro x t ht hne
  exact ⟨t, ht, hne, tyLe_of_eq rfl⟩

theorem stackLe_refl : ∀ (σ : List Ty), stackLe σ σ
  | [] => trivial
  | t :: σ => ⟨⟨tmoves_refl _, fun h => h⟩, stackLe_refl σ⟩

/-- Agreement and coverage are reflexive. -/
theorem decAgree_refl (η : HeapCallableTy) (a : VTy) : decAgree η a a := by
  intro f dec hd; rfl

theorem atomCov_refl : ∀ (η : HeapCallableTy) (a : VTy), atomCov η a a
  | η, .complN p => by
      simp only [atomCov]
      exact ⟨tmovesV_refl _, decAgree_refl _ _, atomCov_refl η p⟩
  | η, .complT => by
      simp only [atomCov]
      exact ⟨tmovesV_refl _, decAgree_refl _ _, True.intro⟩
  | η, .anyValue _ => by
      simp only [atomCov]
      exact ⟨tmovesV_refl _, decAgree_refl _ _, True.intro⟩
  | η, .isValue _ => by
      simp only [atomCov]
      exact ⟨tmovesV_refl _, decAgree_refl _ _, True.intro⟩
  | η, .desc _ => by
      simp only [atomCov]
      exact ⟨tmovesV_refl _, decAgree_refl _ _, True.intro⟩
  | η, .notPresent => by
      simp only [atomCov]
      exact ⟨tmovesV_refl _, decAgree_refl _ _, True.intro⟩

/-- Local Option-membership converters (the eq-in-disguise). -/
theorem mem_opt_eq {a : Ty} : ∀ {o : Option Ty}, a ∈ o → o = some a := by
  intro o h
  cases o with
  | none => exact absurd h (by simp)
  | some b => cases h; rfl

theorem mem_opt_of_eq {a : Ty} {o : Option Ty} (h : o = some a) : a ∈ o := by
  rw [h]; rfl

/-- A successful lookup witnesses a pair in the environment. -/
theorem tyLookup_pair_mem : ∀ (L : TyEnv) (x : «String») (t : Ty),
    tyLookup L x = some t → (x, t) ∈ L := by
  intro L
  induction L with
  | nil => intro x t h; exact absurd h (by simp [tyLookup])
  | cons hd L ih =>
      intro x t h
      obtain ⟨n, t₀⟩ := hd
      simp only [tyLookup] at h
      cases hny : n == x with
      | true =>
          have hnx : n = x := eq_of_beq hny
          subst hnx
          rw [if_pos (by simp)] at h
          have : t₀ = t := by injection h
          subst this
          exact List.mem_cons_self ..
      | false =>
          rw [if_neg (by simpa using hny)] at h
          exact List.mem_cons_of_mem _ (ih x t h)

/-- envStable's meaning: the two environments' lookups agree
    everywhere. This is the stability-to-relation transport — the
    fuel-domination proofs use it to treat a STABILIZED joined
    environment as relationally identical to its input (the
    fixpoint), via the reflexive envLe/envCov. -/
theorem envStable_lookup_eq (Γ' Γ : TyEnv) (h : envStable Γ' Γ = Bool.true) :
    ∀ (x : «String»), tyLookup Γ' x = tyLookup Γ x := by
  have hall : ∀ (p : «String» × Ty), p ∈ Γ' ++ Γ →
      (tyLookup Γ' p.1 == tyLookup Γ p.1) = true := by
    unfold envStable at h
    rw [List.all_eq_true] at h
    exact h
  intro x
  cases hl' : tyLookup Γ' x with
  | none =>
      cases hl : tyLookup Γ x with
      | none => rfl
      | some t =>
          have hmem : (x, t) ∈ Γ' ++ Γ :=
            List.mem_append.mpr (Or.inr (tyLookup_pair_mem _ x t hl))
          have hbeq : (tyLookup Γ' x == tyLookup Γ x) = true := hall (x, t) hmem
          rw [hl'] at hbeq
          exact absurd (eq_of_beq hbeq) (by rw [hl]; simp)
  | some t' =>
      have hmem : (x, t') ∈ Γ' ++ Γ :=
        List.mem_append.mpr (Or.inl (tyLookup_pair_mem _ x t' hl'))
      have hbeq : (tyLookup Γ' x == tyLookup Γ x) = true := hall (x, t') hmem
      rw [hl'] at hbeq
      exact eq_of_beq hbeq

/-- The reflexive envLe under lookup agreement. -/
theorem envLe_of_lookup_eq (Γ' Γ : TyEnv)
    (h : ∀ (x : «String»), tyLookup Γ' x = tyLookup Γ x) : envLe Γ' Γ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases hl' : tyLookup Γ' x with
    | none =>
        cases hl : tyLookup Γ x with
        | none => rfl
        | some t =>
            have hnx : tyLookup Γ' x = tyLookup Γ x := h x
            have hcontra : tyLookup Γ x = none := by rw [← hnx]; exact hl'
            exact absurd hcontra (by rw [hl]; simp)
    | some t' =>
        cases hl : tyLookup Γ x with
        | none =>
            have hnx : tyLookup Γ' x = tyLookup Γ x := h x
            have hcontra : tyLookup Γ' x = none := by rw [hnx]; exact hl
            exact absurd hcontra (by rw [hl']; simp)
        | some t => rfl
  · intro x t' ht'
    have hl' : tyLookup Γ' x = some t' := mem_opt_eq ht'
    rw [h x] at hl'
    exact ⟨t', mem_opt_of_eq hl', tmoves_refl t'⟩
  · intro x t ht hne
    have hl : tyLookup Γ x = some t := mem_opt_eq ht
    rw [← h x] at hl
    exact ⟨t, mem_opt_of_eq hl, hne, tmoves_refl t⟩

theorem tyCov_refl (η : HeapCallableTy) (t : Ty) : tyCov η t t := by
  intro a ha
  exact ⟨a, ha, atomCov_refl η a⟩

/-- The reflexive envCov under lookup agreement. -/
theorem envCov_of_lookup_eq (η : HeapCallableTy) (Γ' Γ : TyEnv)
    (h : ∀ (x : «String»), tyLookup Γ' x = tyLookup Γ x) : envCov η Γ' Γ := by
  intro x t' ht'
  have hl' : tyLookup Γ' x = some t' := mem_opt_eq ht'
  rw [h x] at hl'
  cases hlo : tyLookup Γ x with
  | none => exact absurd hl' (by rw [hlo]; simp)
  | some t =>
      have htt : t = t' := Option.some.inj (hlo.symm.trans hl')
      exact ⟨t, rfl, htt ▸ tyCov_refl η t'⟩

/-- envStable gives the reflexive envLe (the stabilized joined
    environment is relationally its input). -/
theorem envStable_envLe (Γ' Γ : TyEnv) (h : envStable Γ' Γ = Bool.true) :
    envLe Γ' Γ := envLe_of_lookup_eq Γ' Γ (envStable_lookup_eq Γ' Γ h)

/-- envStable gives the reflexive envCov. -/
theorem envStable_envCov (η : HeapCallableTy) (Γ' Γ : TyEnv)
    (h : envStable Γ' Γ = Bool.true) : envCov η Γ' Γ :=
  envCov_of_lookup_eq η Γ' Γ (envStable_lookup_eq Γ' Γ h)

theorem stackCov_refl : ∀ (η : HeapCallableTy) (σ : List Ty), stackCov η σ σ
  | _, [] => True.intro
  | η, t :: σ => ⟨tyCov_refl η t, stackCov_refl η σ⟩

theorem envCov_refl (η : HeapCallableTy) (Γ : TyEnv) : envCov η Γ Γ := by
  intro x t ht
  exact ⟨t, ht, tyCov_refl η t⟩

theorem worldLe_refl (w : World) : worldLe w w :=
  ⟨rfl, envLe_refl w.Γ, stackLe_refl w.σ,
    envCov_refl w.η w.Γ, stackCov_refl w.η w.σ⟩

/-- Coverage through extended environments. -/
theorem envCov_cons {η : HeapCallableTy} {Γ' Γ : TyEnv} {x : «String»}
    {t' t : Ty} (hΓ : envCov η Γ' Γ) (h : tyCov η t' t) :
    envCov η ((x, t') :: Γ') ((x, t) :: Γ) := by
  intro y s' hs'
  by_cases hxy : x = y
  · subst hxy
    simp only [tyLookup, beq_self_eq_true, if_true, Option.some.injEq] at hs'
    subst hs'
    exact ⟨t, by simp [tyLookup], h⟩
  · simp only [tyLookup, if_neg (fun he => hxy (beq_iff_eq.mp he))] at hs'
    obtain ⟨s, hs, hcs⟩ := hΓ y s' hs'
    exact ⟨s, by
      simp only [tyLookup, if_neg (fun he => hxy (beq_iff_eq.mp he))]
      exact hs, hcs⟩

theorem tyCov_cons {η : HeapCallableTy} {a' a : Ty} {σ' σ : List Ty}
    (h : stackCov η (a' :: σ') (a :: σ)) :
    tyCov η a' a ∧ stackCov η σ' σ := h

theorem stackCov_cons_intro {η : HeapCallableTy} {a' a : Ty} {σ' σ : List Ty}
    (h : tyCov η a' a) (hrest : stackCov η σ' σ) :
    stackCov η (a' :: σ') (a :: σ) := ⟨h, hrest⟩

theorem stackCov_drop : ∀ {σ' σ : List Ty} (n : Nat) {η : HeapCallableTy},
    stackCov η σ' σ → stackCov η (σ'.drop n) (σ.drop n)
  | _, _, 0, _, h => h
  | [], [], _ + 1, _, _ => True.intro
  | a' :: σ', a :: σ, n + 1, η, h => by
      show stackCov η (List.drop n σ') (List.drop n σ)
      exact stackCov_drop n h.2
termination_by σ' => sizeOf σ'
decreasing_by all_goals simp_wf <;> omega

/-- Coverage of a singleton below a covered atom. -/
theorem atomCov_single {η : HeapCallableTy} {a' a : VTy}
    (h : atomCov η a' a) :
    tyCov η [a'] [a] := by
  intro b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact ⟨a, by simp, h⟩

/-- The pure atoms (no descriptor class, no non-callable object
    class): anything below a pure atom agrees with it on every
    decider the fused-test stratum consults. -/
def pureAtom (a : VTy) : Prop :=
  match a with
  | .anyValue .desc => False
  | .anyValue (.obj Bool.false) => False
  | _ => True

def pureAtomDeep : VTy → Prop
  | .anyValue .desc | .anyValue (.obj Bool.false) => False
  | .complN p => pureAtomDeep p
  | _ => True

theorem pureAtomDeep_shallow {a : VTy} (h : pureAtomDeep a) : pureAtom a := by
  cases a with
  | complN p => trivial
  | anyValue c =>
      cases c with
      | desc => exact h
      | obj b => cases b <;> exact h
      | undef | null | bool | num | str | list => trivial
  | complT | isValue _ | desc _ | notPresent => trivial

theorem decAgree_complN {η : HeapCallableTy} {q p : VTy} :
    decAgree η (.complN q) (.complN p) := by
  intro f dec hd
  unfold predDecide at hd
  split at hd
  all_goals first
    | (injection hd with h; subst h; rfl)
    | cases hd

theorem decAgree_of_pure_cover {η : HeapCallableTy} {a' a : VTy}
    (h : tmovesV a' a = Bool.true) (hp : pureAtom a) : decAgree η a' a := by
  intro f dec hd
  unfold predDecide at hd
  split at hd
  · injection hd with hdec
    subst hdec
    cases a' with
    | desc fs' =>
        cases a with
        | desc fs => simp_all [tmovesV]
        | anyValue c =>
            cases c <;> simp_all [tmovesV, pureAtom, decide_eq_true_eq]
        | complN q | complT | isValue _ | notPresent => simp_all [tmovesV]
    | anyValue c' =>
        cases a with
        | anyValue c =>
            cases c' <;> cases c <;>
              simp_all [tmovesV, pureAtom, decide_eq_true_eq]
        | complN q | complT | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV]
    | complN q =>
        cases a with
        | complN p => simp_all [tmovesV]
        | complT | anyValue _ | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV]
    | complT =>
        cases a with
        | complT => simp_all [tmovesV]
        | complN _ | anyValue _ | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV]
    | isValue v =>
        cases a with
        | isValue w => simp_all [tmovesV]
        | anyValue c =>
            cases v <;> cases c <;>
              simp_all [tmovesV, tagOf, pureAtom, decide_eq_true_eq,
                beq_iff_eq]
        | complN _ | complT | desc _ | notPresent => simp_all [tmovesV]
    | notPresent =>
        cases a with
        | notPresent => simp_all [tmovesV]
        | complN _ | complT | anyValue _ | isValue _ | desc _ =>
            simp_all [tmovesV]
  · injection hd with hdec
    subst hdec
    cases a' with
    | desc fs' =>
        cases a with
        | desc fs => simp_all [tmovesV]
        | anyValue c =>
            cases c <;> simp_all [tmovesV, pureAtom, decide_eq_true_eq]
        | complN q | complT | isValue _ | notPresent => simp_all [tmovesV]
    | anyValue c' =>
        cases a with
        | anyValue c =>
            cases c' <;> cases c <;>
              simp_all [tmovesV, pureAtom, decide_eq_true_eq]
        | complN q | complT | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV]
    | complN q =>
        cases a with
        | complN p => simp_all [tmovesV]
        | complT | anyValue _ | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV]
    | complT =>
        cases a with
        | complT => simp_all [tmovesV]
        | complN _ | anyValue _ | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV]
    | isValue v =>
        cases a with
        | isValue w => simp_all [tmovesV]
        | anyValue c =>
            cases v <;> cases c <;>
              simp_all [tmovesV, tagOf, pureAtom, decide_eq_true_eq,
                beq_iff_eq]
        | complN _ | complT | desc _ | notPresent => simp_all [tmovesV]
    | notPresent =>
        cases a with
        | notPresent => simp_all [tmovesV]
        | complN _ | complT | anyValue _ | isValue _ | desc _ =>
            simp_all [tmovesV]
  · injection hd with hdec
    subst hdec
    cases a' with
    | desc fs' =>
        cases a with
        | desc fs => simp_all [tmovesV, isCallableAtom]
        | anyValue c =>
            cases c <;> simp_all [tmovesV, pureAtom, decide_eq_true_eq,
              isCallableAtom]
        | complN q | complT | isValue _ | notPresent =>
            simp_all [tmovesV, isCallableAtom]
    | anyValue c' =>
        cases a with
        | anyValue c =>
            cases c' <;> cases c <;>
              simp_all [tmovesV, pureAtom, decide_eq_true_eq,
                isCallableAtom]
        | complN q | complT | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV, isCallableAtom]
    | complN q =>
        cases a with
        | complN p => simp_all [tmovesV, isCallableAtom]
        | complT | anyValue _ | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV, isCallableAtom]
    | complT =>
        cases a with
        | complT => simp_all [tmovesV, isCallableAtom]
        | complN _ | anyValue _ | isValue _ | desc _ | notPresent =>
            simp_all [tmovesV, isCallableAtom]
    | isValue v =>
        cases a with
        | isValue w => simp_all [tmovesV, isCallableAtom, beq_iff_eq]
        | anyValue c =>
            cases v <;> cases c <;>
              simp_all [tmovesV, tagOf, pureAtom, isCallableAtom,
                decide_eq_true_eq, beq_iff_eq]
        | complN _ | complT | desc _ | notPresent =>
            simp_all [tmovesV, isCallableAtom]
    | notPresent =>
        cases a with
        | notPresent => simp_all [tmovesV, isCallableAtom]
        | complN _ | complT | anyValue _ | isValue _ | desc _ =>
            simp_all [tmovesV, isCallableAtom]
  · cases hd

theorem atomCov_of_pure_cover (η : HeapCallableTy) :
    ∀ {a' a : VTy},
    tmovesV a' a = Bool.true → pureAtomDeep a → atomCov η a' a := by
  intro a' a h hp
  cases a' with
  | complN q =>
      cases a with
      | complN p =>
          simp only [atomCov]
          exact ⟨h, decAgree_complN, atomCov_of_pure_cover η h hp⟩
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [atomCov]
          exact ⟨h, decAgree_of_pure_cover h (pureAtomDeep_shallow hp),
            True.intro⟩
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      simp only [atomCov]
      exact ⟨h, decAgree_of_pure_cover h (pureAtomDeep_shallow hp),
        True.intro⟩

/-- Projections and the complN intro for atomCov (the definition is a
    recursive match, so access goes through these). -/
theorem atomCov_tmoves {η : HeapCallableTy} {a' a : VTy}
    (h : atomCov η a' a) : tmovesV a' a = Bool.true := by
  cases a' with
  | complN q =>
      cases a with
      | complN r => simp only [atomCov] at h; exact h.1
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [atomCov] at h; exact h.1
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      simp only [atomCov] at h; exact h.1

theorem atomCov_dec {η : HeapCallableTy} {a' a : VTy}
    (h : atomCov η a' a) : decAgree η a' a := by
  cases a' with
  | complN q =>
      cases a with
      | complN r => simp only [atomCov] at h; exact h.2.1
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [atomCov] at h; exact h.2.1
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      simp only [atomCov] at h; exact h.2.1

theorem atomCov_pay {η : HeapCallableTy} {q r : VTy}
    (h : atomCov η (.complN q) (.complN r)) : atomCov η q r := by
  simp only [atomCov] at h
  exact h.2.2

/-- complN-wrapping preserves coverage. -/
theorem atomCov_complN_of {η : HeapCallableTy} {p' p : VTy}
    (h : atomCov η p' p) : atomCov η (.complN p') (.complN p) := by
  have h1 : tmovesV p' p = Bool.true := atomCov_tmoves h
  show tmovesV (.complN p') (.complN p) = Bool.true
    ∧ decAgree η (.complN p') (.complN p) ∧ _
  exact ⟨by simpa only [tmovesV] using h1, decAgree_complN, h⟩

/-- complNormals preserves coverage (through the complN payloads). -/
theorem tyCov_complNormals {η : HeapCallableTy} {t' t : Ty}
    (h : tyCov η t' t) : tyCov η (complNormals t') (complNormals t) := by
  intro m' hm'
  simp only [complNormals, List.mem_filterMap] at hm'
  obtain ⟨a', ha', hma'⟩ := hm'
  obtain ⟨a, ha, hac⟩ := h a' ha'
  have h1 := atomCov_tmoves hac
  cases a' with
  | complN p' =>
      have hm2 : some (VTy.complN p') = some m' := hma'
      injection hm2 with hma'
      subst hma'
      cases a with
      | complN p =>
          refine ⟨.complN p, by
            simp only [complNormals, List.mem_filterMap]
            exact ⟨.complN p, ha, rfl⟩,
            atomCov_complN_of (atomCov_pay hac)⟩
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          exact absurd h1 (by simp [tmovesV])
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      have hm2 : (none : Option VTy) = some m' := hma'
      contradiction

theorem envLe_cons {Γ' Γ : TyEnv} {x : «String»} {t' t : Ty}
    (hΓ : envLe Γ' Γ) (hslot : slotLe t' t) :
    envLe ((x, t') :: Γ') ((x, t) :: Γ) := by
  obtain ⟨hex, hcov, hne⟩ := hΓ
  refine ⟨?_, ?_, ?_⟩
  · intro y
    by_cases h : x = y
    · subst h
      simp [tyLookup]
    · simp only [tyLookup, if_neg (fun he => h (beq_iff_eq.mp he))]
      exact hex y
  · intro y s' hs'
    by_cases h : x = y
    · subst h
      simp only [tyLookup, beq_self_eq_true, if_true, Option.mem_some,
        List.mem_singleton] at hs'
      subst hs'
      simp only [tyLookup, beq_self_eq_true, if_true, Option.mem_some,
        List.mem_singleton]
      exact ⟨t, rfl, hslot.1⟩
    · simp only [tyLookup, if_neg (fun he => h (beq_iff_eq.mp he))] at hs'
      obtain ⟨s, hs, hle⟩ := hcov y s' hs'
      refine ⟨s, ?_, hle⟩
      simp only [tyLookup, if_neg (fun he => h (beq_iff_eq.mp he))]
      exact hs
  · intro y s hs hne2
    by_cases h : x = y
    · subst h
      simp only [tyLookup, beq_self_eq_true, if_true, Option.mem_some,
        List.mem_singleton] at hs
      refine ⟨t', by simp [tyLookup], hslot.2 (by rw [hs]; exact hne2),
        by rw [← hs]; exact hslot.1⟩
    · simp only [tyLookup, if_neg (fun he => h (beq_iff_eq.mp he))] at hs
      obtain ⟨w, hw, hne_w, hle_w⟩ := hne y s hs hne2
      refine ⟨w, ?_, hne_w, hle_w⟩
      simp only [tyLookup, if_neg (fun he => h (beq_iff_eq.mp he))]
      exact hw

theorem stackLe_cons {a' a : Ty} {σ' σ : List Ty}
    (h : stackLe (a' :: σ') (a :: σ)) : slotLe a' a ∧ stackLe σ' σ := h

theorem stackLe_cons_intro {a' a : Ty} {σ' σ : List Ty}
    (hslot : slotLe a' a) (h : stackLe σ' σ) : stackLe (a' :: σ') (a :: σ) :=
  ⟨hslot, h⟩

theorem envLe_lookup_cov {Γ' Γ : TyEnv} (h : envLe Γ' Γ) {x : «String»}
    {t : Ty} (ht : tyLookup Γ x = some t) (hne : t ≠ []) :
    ∃ t', tyLookup Γ' x = some t' ∧ tyLe t' t := by
  obtain ⟨-, -, hne3⟩ := h
  obtain ⟨t', ht', -, hle⟩ := hne3 x t ht hne
  exact ⟨t', ht', hle⟩

/- ## Proof layer IX: covariance of the expression summary -/

def slotsLe : List Ty → List Ty → Prop
  | [], [] => True
  | t :: ts, u :: us => slotLe t u ∧ slotsLe ts us
  | _, _ => False

theorem slotLe_refl (t : Ty) : slotLe t t :=
  ⟨tmoves_refl t, fun h => h⟩

theorem slotsLe_mem {ts' ts : List Ty} (h : slotsLe ts' ts) :
    ∀ t' ∈ ts', ∃ t ∈ ts, tyLe t' t := by
  induction ts generalizing ts' with
  | nil =>
      cases ts' with
      | nil => intro t' ht'; cases ht'
      | cons a as => simp [slotsLe] at h
  | cons t ts ih =>
      cases ts' with
      | nil => simp [slotsLe] at h
      | cons t'' ts'' =>
          obtain ⟨hslot, hrest⟩ := h
          intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | hm
          · exact ⟨t, List.mem_cons.mpr (Or.inl rfl), hslot.1⟩
          · obtain ⟨u, hu, hle⟩ := ih hrest t' hm
            exact ⟨u, List.mem_cons.mpr (Or.inr hu), hle⟩

theorem slotLe_tyLe {t' t : Ty} (h : slotLe t' t) : tyLe t' t := h.1

/-- The atom-cover form of tyLe. -/
theorem tyLe_cov_atoms {t' t : Ty} (h : tyLe t' t) :
    ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true := by
  unfold tyLe tmoves at h
  simp only [List.all_eq_true, List.any_eq_true] at h
  exact h

/-- A complN atom only covers complN atoms. -/
theorem tmovesV_complN_inv {p : VTy} {b : VTy}
    (h : tmovesV (.complN p) b = Bool.true) : ∃ q, b = .complN q := by
  cases b with
  | complN q => exact ⟨q, rfl⟩
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      simp [tmovesV] at h

/-- Under complN, coverage is payload coverage. -/
theorem tmovesV_complN {p q : VTy} :
    tmovesV (.complN p) (.complN q) = tmovesV p q := rfl

/-- A bare atom never covers a completion atom. -/
theorem isBareVTy_of_cover {a' a : VTy}
    (hb : isBareVTy a = Bool.true) (h : tmovesV a' a = Bool.true) :
    isBareVTy a' = Bool.true := by
  cases a with
  | complN p => simp [isBareVTy] at hb
  | complT => simp [isBareVTy] at hb
  | anyValue c =>
      cases a' with
      | complN p => simp [tmovesV] at h
      | complT => simp [tmovesV] at h
      | anyValue c' | isValue _ | desc _ | notPresent => rfl
  | isValue v =>
      cases a' with
      | complN p => simp [tmovesV] at h
      | complT => simp [tmovesV] at h
      | anyValue c' | isValue _ | desc _ | notPresent => rfl
  | desc fs =>
      cases a' with
      | complN p => simp [tmovesV] at h
      | complT => simp [tmovesV] at h
      | anyValue c' =>
          cases c' with
          | desc => rfl
          | undef | null | bool | num | str | obj | list => simp [tmovesV] at h
      | isValue _ | desc _ | notPresent => rfl
  | notPresent =>
      cases a' with
      | complN p | complT => simp [tmovesV] at h
      | anyValue c' | isValue _ | desc _ | notPresent => rfl

theorem payloadOf_pure : ∀ (t : Ty) (ps : Ty), payloadOf t = some ps →
    ∀ a ∈ t, ∃ p, a = .complN p := by
  intro t
  induction t with
  | nil => intro ps hp a ha; cases ha
  | cons b rest ih =>
      intro ps hp a ha
      cases b with
      | complN p =>
          cases rest with
          | nil =>
              simp only [payloadOf] at hp
              match List.mem_cons.mp ha with
              | Or.inl he => exact ⟨p, he⟩
              | Or.inr hr => cases hr
          | cons c rest' =>
              simp only [payloadOf] at hp
              cases hrest : payloadOf (c :: rest') with
              | none => rw [hrest] at hp; simp at hp
              | some rs =>
                  rw [hrest] at hp
                  simp only [Option.some.injEq] at hp
                  match List.mem_cons.mp ha with
                  | Or.inl he => exact ⟨p, he⟩
                  | Or.inr hr => exact ih rs hrest a hr
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [payloadOf] at hp; simp at hp

theorem payloadsOf_ne {t : Ty} (hne : t ≠ [])
    (hpure : ∀ a ∈ t, ∃ p, a = .complN p) : payloadsOf t ≠ [] := by
  match t, hne, hpure with
  | a :: rest, _, hpure =>
      obtain ⟨p, hp⟩ := hpure a (List.mem_cons_self ..)
      subst hp
      simp [payloadsOf]

theorem payloadOf_eq : ∀ (t : Ty), (∀ a ∈ t, ∃ p, a = .complN p) →
    t ≠ [] → payloadOf t = some (payloadsOf t) := by
  intro t
  induction t with
  | nil => intro _ hne; exact absurd rfl hne
  | cons a rest ih =>
      intro hpure hne
      obtain ⟨p, hp⟩ := hpure a (List.mem_cons_self ..)
      subst hp
      cases rest with
      | nil => simp [payloadOf, payloadsOf]
      | cons b rest' =>
          have hrestne : b :: rest' ≠ [] := fun hc => by cases hc
          have hpurerest : ∀ x ∈ b :: rest', ∃ p, x = .complN p :=
            fun x hx => hpure x (List.mem_cons_of_mem _ hx)
          simp only [payloadOf]
          rw [ih hpurerest hrestne]
          simp [payloadsOf]

theorem payloadsOf_cov {t' t : Ty} (hcov : ∀ a' ∈ t', ∃ a ∈ t,
    tmovesV a' a = Bool.true) : ∀ p' ∈ payloadsOf t', ∃ p ∈ payloadsOf t,
    tmovesV p' p = Bool.true := by
  intro p' hp'
  simp only [payloadsOf, List.mem_flatMap] at hp'
  obtain ⟨a', ha', hmem'⟩ := hp'
  obtain ⟨a, ha, haa⟩ := hcov a' ha'
  cases a with
  | complN q =>
      refine ⟨q, ?_, ?_⟩
      · simp only [payloadsOf, List.mem_flatMap]
        exact ⟨.complN q, ha, by simp⟩
      · cases a' with
        | complN r =>
            have heq : p' = r := by simpa using hmem'
            rw [← tmovesV_complN, heq]
            exact haa
        | complT | anyValue _ | isValue _ | desc _ | notPresent =>
            simp [tmovesV] at haa
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      cases a' with
      | complN r => simp [tmovesV] at haa
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          have hnil : p' ∈ ([] : Ty) := hmem'
          exact absurd hnil (by simp)

/-- payloadOf is covariant on pure slots. -/
theorem payloadOf_cov {t' t : Ty} (h : slotLe t' t) {ps : Ty}
    (hp : payloadOf t = some ps) : ∃ ps', payloadOf t' = some ps'
      ∧ slotLe ps' ps := by
  have hpure : ∀ a ∈ t, ∃ p, a = .complN p :=
    payloadOf_pure t ps hp
  have hne : t ≠ [] := by
    intro hc
    subst hc
    simp [payloadOf] at hp
  rw [payloadOf_eq t hpure hne] at hp
  simp only [Option.some.injEq] at hp
  subst hp
  have hne' : t' ≠ [] := fun hc => h.2 hne hc
  have hpure' : ∀ a' ∈ t', ∃ p, a' = .complN p := by
    intro a' ha'
    obtain ⟨a, ha, haa⟩ := tyLe_cov_atoms h.1 a' ha'
    obtain ⟨q, hq⟩ := hpure a ha
    rw [hq] at haa
    cases a' with
    | complN p' => exact ⟨p', rfl⟩
    | complT | anyValue _ | isValue _ | desc _ | notPresent =>
        simp [tmovesV] at haa
  refine ⟨payloadsOf t', payloadOf_eq t' hpure' hne', ?_, ?_⟩
  · unfold tyLe tmoves
    simp only [List.all_eq_true, List.any_eq_true]
    exact payloadsOf_cov (fun a' ha' => tyLe_cov_atoms h.1 a' ha')
  · intro _
    exact payloadsOf_ne hne' hpure'

/-- Whole-slot lookup covariance: existence + cover + no refined bottom. -/
theorem envLe_lookup_cov_full {Γ' Γ : TyEnv} (h : envLe Γ' Γ) {x : «String»}
    {t : Ty} (ht : tyLookup Γ x = some t) :
    ∃ t', tyLookup Γ' x = some t' ∧ slotLe t' t := by
  obtain ⟨hex, hcov, hne⟩ := h
  have h1 : (tyLookup Γ' x).isSome = Bool.true := by
    rw [hex, ht]; rfl
  cases hl' : tyLookup Γ' x with
  | none => rw [hl'] at h1; simp at h1
  | some t' =>
      refine ⟨t', rfl, ?_, ?_⟩
      · obtain ⟨t0, ht0, hle0⟩ := hcov x t' (by rw [hl']; exact Option.mem_some_self t')
        rw [ht] at ht0
        have heq0 : t = t0 := by simpa using ht0
        rw [heq0]
        exact hle0
      · intro hne0
        obtain ⟨t1, ht1, hne1, _⟩ := hne x t (by rw [ht]; exact Option.mem_some_self t) hne0
        rw [hl'] at ht1
        have heq1 : t' = t1 := by simpa using ht1
        rw [heq1]
        exact hne1

theorem bareOf_pure : ∀ (t bs : Ty), bareOf t = some bs →
    ∀ a ∈ t, isBareVTy a = Bool.true := by
  intro t
  induction t with
  | nil => intro bs hb a ha; cases ha
  | cons b rest ih =>
      intro bs hb a ha
      simp only [bareOf] at hb
      cases hib : isBareVTy b with
      | false => rw [hib] at hb; simp at hb
      | true =>
          rw [hib] at hb
          simp only [Option.map_eq_some_iff] at hb
          obtain ⟨bs', hbs', heq⟩ := hb
          match List.mem_cons.mp ha with
          | Or.inl he => rw [he]; exact hib
          | Or.inr hr => exact ih bs' hbs' a hr

theorem bareOf_eq_self {t : Ty} (hpure : ∀ a ∈ t, isBareVTy a = Bool.true) :
    bareOf t = some t := by
  induction t with
  | nil => rfl
  | cons a rest ih =>
      have hrest : ∀ x ∈ rest, isBareVTy x = Bool.true :=
        fun x hx => hpure x (List.mem_cons_of_mem _ hx)
      simp only [bareOf, hpure a (List.mem_cons_self ..), ih hrest]
      rfl

theorem bareOf_cov {t' t : Ty} (h : slotLe t' t) {bs : Ty}
    (hb : bareOf t = some bs) : bareOf t' = some t' ∧ slotLe t' bs := by
  have hpure := bareOf_pure t bs hb
  have hbs : t = bs := by
    have := bareOf_eq_self (t := t) hpure
    rw [this, Option.some.injEq] at hb
    exact hb
  subst hbs
  have hpure' : ∀ a' ∈ t', isBareVTy a' = Bool.true := by
    intro a' ha'
    obtain ⟨a, ha, haa⟩ := tyLe_cov_atoms h.1 a' ha'
    exact isBareVTy_of_cover (hpure a ha) haa
  refine ⟨bareOf_eq_self hpure', h⟩

theorem complN_map_cov {t' t : Ty} (h : slotLe t' t) :
    slotLe (t'.map VTy.complN) (t.map VTy.complN) := by
  refine ⟨?_, ?_⟩
  · unfold tyLe tmoves
    simp only [List.all_eq_true, List.any_eq_true, List.mem_map]
    intro a ha
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b, hb, hbb⟩ := tyLe_cov_atoms h.1 a' ha'
    exact ⟨.complN b, by simp [hb], by
      rw [tmovesV_complN]; exact hbb⟩
  · intro hne hnil
    exact absurd (List.map_eq_nil_iff.mp hnil) (h.2 (fun hc => hne (by rw [hc]; rfl)))

/-- The three possible isObject verdicts are all below [.anyValue .bool]. -/
theorem isObject_result_le (r : Ty)
    (h : r = [.isValue (.boolean Bool.true)]
      ∨ r = [.isValue (.boolean Bool.false)] ∨ r = [.anyValue .bool]) :
    tyLe r [.anyValue .bool] := by
  cases h with
  | inl h => subst h; unfold tyLe tmoves; simp [tmovesV, tagOf]
  | inr h =>
      cases h with
      | inl h => subst h; unfold tyLe tmoves; simp [tmovesV, tagOf]
      | inr h => subst h; exact tmoves_refl _

/- removeTy lemmas for the punctured difference (removeAtom).

    The boolean puncture only fires when T carries a boolean
    SINGLETON; when it does not (every corpus split site tests
    object/string/undefined/... types), removeTy is the plain filter
    and the old reasoning applies via removeTy_noBool. -/

theorem isBoolSing_inv {c : VTy} {b : Bool}
    (h : isBoolSing b c = Bool.true) : c = .isValue (.boolean b) := by
  cases c with
  | isValue v =>
      cases v with
      | boolean b2 => cases b2 <;> simp only [isBoolSing] at h <;> simp_all
      | undefined | null | number _ | str _ | obj _
      | listV _ | descV _ | compl _ _ => simp [isBoolSing] at h
  | complN p | complT | anyValue _ | desc _ | notPresent =>
      simp [isBoolSing] at h
theorem isBoolClass_inv {c : VTy}
    (h : isBoolClass c = Bool.true) : c = .anyValue .bool := by
  cases c with
  | anyValue c2 =>
      cases c2 with
      | bool => rfl
      | undef | null | num | str | obj | list | desc => simp [isBoolClass] at h
  | complN p | complT | isValue _ | desc _ | notPresent =>
      simp [isBoolClass] at h
theorem isBoolClass_reduce :
    isBoolClass (.anyValue .bool) = Bool.true := rfl

theorem T_has_sing (T : Ty) (b : Bool)
    (h : T.any (isBoolSing b) = Bool.true) :
    (.isValue (.boolean b)) ∈ T := by
  obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp h
  exact (isBoolSing_inv hcc) ▸ hc

theorem removeAtom_noBool {a : VTy} {T : Ty}
    (hnb : ∀ b ∈ T, (match b with
      | .isValue (.boolean _) => False | _ => True)) :
    removeAtom a T
      = (if T.any (fun b => tmovesV a b) then ([] : Ty) else [a]) := by
  unfold removeAtom
  cases hf : T.any (fun b => tmovesV a b) with
  | true => rfl
  | false =>
      cases hbl : isBoolClass a with
      | true =>
          have h1 : T.any (isBoolSing Bool.true) = Bool.false := by
            cases h : T.any (isBoolSing Bool.true) with
            | true =>
                exfalso
                obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp h
                have hmem : (.isValue (.boolean Bool.true)) ∈ T :=
                  (isBoolSing_inv hcc) ▸ hc
                exact hnb _ hmem
            | false => rfl
          have h2 : T.any (isBoolSing Bool.false) = Bool.false := by
            cases h : T.any (isBoolSing Bool.false) with
            | true =>
                exfalso
                obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp h
                have hmem : (.isValue (.boolean Bool.false)) ∈ T :=
                  (isBoolSing_inv hcc) ▸ hc
                exact hnb _ hmem
            | false => rfl
          rw [h1, h2, isBoolClass_inv hbl]
          rfl
      | false => rfl
theorem removeTy_noBool {S T : Ty}
    (hnb : ∀ b ∈ T, (match b with
      | .isValue (.boolean _) => False | _ => True)) :
    removeTy S T
      = S.filter (fun a => !T.any (fun b => tmovesV a b)) := by
  induction S with
  | nil => rfl
  | cons a rest ih =>
      simp only [removeTy, List.flatMap_cons]
      rw [removeAtom_noBool hnb]
      cases h : T.any (fun b => tmovesV a b) with
  | true =>
      show ([] : Ty) ++ List.flatMap (fun a => removeAtom a T) rest = _
      rw [show List.flatMap (fun a => removeAtom a T) rest = removeTy rest T from rfl, ih]
      simp only [List.nil_append, List.filter, h, Bool.not_true, reduceIte]
  | false =>
      show [a] ++ List.flatMap (fun a => removeAtom a T) rest = _
      rw [show List.flatMap (fun a => removeAtom a T) rest = removeTy rest T from rfl, ih]
      rw [List.filter_cons_of_pos (by simp [h])]
      rfl

theorem removeTy_nil_imp {t T : Ty}
    (hnb : ∀ b ∈ T, (match b with
      | .isValue (.boolean _) => False | _ => True))
    (hr : removeTy t T = []) :
    tmoves t T = Bool.true := by
  rw [removeTy_noBool hnb] at hr
  unfold tmoves
  simp only [List.all_eq_true]
  intro a ha
  have hni : a ∉ List.filter (fun a => !T.any (fun b => tmovesV a b)) t := by
    rw [hr]
    intro hc
    cases hc
  cases hp : T.any (fun b => tmovesV a b) with
  | false =>
      exact absurd (by
        simp only [List.mem_filter]
        exact ⟨ha, by simp [hp]⟩) hni
  | true => rfl

theorem removeTy_nil_flat {t T : Ty} (hr : removeTy t T = []) :
    ∀ a ∈ t, removeAtom a T = [] := by
  intro a ha
  cases h : removeAtom a T with
  | nil => rfl
  | cons x xs =>
      exact absurd (show x ∈ removeTy t T from List.mem_flatMap.mpr
        ⟨a, ha, h ▸ (List.mem_cons.mpr (Or.inl rfl))⟩)
        (by rw [hr]; intro hc; cases hc)

/-- What can sit under the boolean class atom. -/
theorem covers_boolClass {a : VTy}
    (h : tmovesV a (.anyValue .bool) = Bool.true) :
    a = .anyValue .bool ∨ a = .isValue (.boolean Bool.true)
      ∨ a = .isValue (.boolean Bool.false) := by
  cases a with
  | anyValue c =>
      cases c with
      | bool => exact Or.inl rfl
      | undef | null | num | str | obj | list | desc => simp [tmovesV] at h
  | complN p | complT => simp [tmovesV] at h
  | isValue v =>
      cases v with
      | boolean b =>
          cases b with
          | true => exact Or.inr (Or.inl rfl)
          | false => exact Or.inr (Or.inr rfl)
      | undefined | null | number _ | str _ | obj _
      | listV _ | descV _ | compl _ _ => simp [tmovesV, tagOf] at h
  | desc _ | notPresent => simp [tmovesV] at h

/-- Only the boolean class covers the boolean class. -/
theorem boolClass_cover {b : VTy}
    (h : tmovesV (.anyValue .bool) b = Bool.true) :
    b = .anyValue .bool := by
  cases b with
  | anyValue c =>
      cases c with
      | bool => rfl
      | undef | null | num | str | obj | list | desc => simp [tmovesV] at h
  | complN _ | complT | isValue _ | desc _ | notPresent => simp [tmovesV] at h

/-- The bool class, filter-kept, removes to [] only via both
    singleton verdicts present in T. -/
theorem boolClass_removed_sings {T : Ty}
    (hkept : T.any (fun c => tmovesV (.anyValue .bool) c) = Bool.false)
    (hr : removeAtom (.anyValue .bool) T = []) :
    T.any (isBoolSing Bool.true) = Bool.true
      ∧ T.any (isBoolSing Bool.false) = Bool.true := by
  cases hc1 : T.any (isBoolSing Bool.true) with
  | true =>
      refine ⟨rfl, ?_⟩
      cases hc2 : T.any (isBoolSing Bool.false) with
      | true => rfl
      | false =>
          exfalso
          simp only [removeAtom, hkept, hc2, Bool.true_and] at hr
          rw [hc1] at hr
          simp only [reduceIte] at hr
          exact List.cons_ne_nil _ _ hr
  | false =>
      exfalso
      cases hc2 : T.any (isBoolSing Bool.false) with
      | true =>
          simp only [removeAtom, hkept, hc1, Bool.false_and] at hr
          rw [hc2] at hr
          simp only [reduceIte] at hr
          exact List.cons_ne_nil _ _ hr
      | false =>
          rw [removeAtom, hkept, hc1, hc2] at hr
          simp only [Bool.false_and, reduceIte] at hr
          exact List.cons_ne_nil _ _ hr

theorem removeTy_nil_cov {t' t T : Ty} (h : slotLe t' t)
    (hr : removeTy t T = []) : removeTy t' T = [] := by
  cases hr' : removeTy t' T with
  | nil => rfl
  | cons x' rest' =>
      exfalso
      have hx' : x' ∈ removeTy t' T := by
        rw [hr']
        exact List.mem_cons_self ..
      simp only [removeTy, List.mem_flatMap] at hx'
      obtain ⟨b', hb', hxm⟩ := hx'
      obtain ⟨b, hb, hbb⟩ := tyLe_cov_atoms h.1 b' hb'
      have hbn : removeAtom b T = [] := removeTy_nil_flat hr b hb
      cases hf' : T.any (fun c => tmovesV b' c) with
      | true =>
          simp only [removeAtom, hf', reduceIte] at hxm
          cases hxm
      | false =>
          have hbf : T.any (fun c => tmovesV b c) = Bool.false := by
            cases hbf : T.any (fun c => tmovesV b c) with
            | true =>
                exfalso
                obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hbf
                rw [List.any_eq_true.mpr ⟨c, hc1, tmovesV_trans hbb hc2⟩]
                  at hf'
                exact Bool.noConfusion hf'
            | false => rfl
          cases hb'eq : isBoolClass b' with
          | true =>
              have hbl' : b' = .anyValue .bool := isBoolClass_inv hb'eq
              subst hbl'
              have hbl : b = .anyValue .bool := boolClass_cover hbb
              rw [hbl] at hbn
              rw [hbn] at hxm
              cases hxm
          | false =>
              simp only [removeAtom, hf', hb'eq, reduceIte,
                List.mem_singleton] at hxm
              cases hbeq : isBoolClass b with
              | true =>
                  have hbl : b = .anyValue .bool := isBoolClass_inv hbeq
                  rw [hbl] at hbb
                  obtain ⟨hs1, hs2⟩ := boolClass_removed_sings
                    (show T.any (fun c => tmovesV (.anyValue .bool) c)
                        = Bool.false from by rw [← hbl]; exact hbf)
                    (show removeAtom (.anyValue .bool) T = [] from by
                      rw [← hbl]; exact hbn)
                  have h1 : (.isValue (.boolean Bool.true)) ∈ T :=
                    T_has_sing T Bool.true hs1
                  have h2 : (.isValue (.boolean Bool.false)) ∈ T :=
                    T_has_sing T Bool.false hs2
                  rcases covers_boolClass hbb with rfl | rfl | rfl
                  · rw [isBoolClass_reduce] at hb'eq
                    exact Bool.noConfusion hb'eq
                  · rw [List.any_eq_true.mpr ⟨_, h1, tmovesV_refl _⟩] at hf'
                    exact Bool.noConfusion hf'
                  · rw [List.any_eq_true.mpr ⟨_, h2, tmovesV_refl _⟩] at hf'
                    exact Bool.noConfusion hf'
              | false =>
                  simp only [removeAtom, hbf, hbeq, reduceIte] at hbn
                  cases hbn

/-- Coverage of the empty refined slot. -/
theorem tyCov_nil {η : HeapCallableTy} {t : Ty} : tyCov η [] t := by
  intro a ha
  cases ha

/-- Coverage distributes over append. -/
theorem tyCov_append {η : HeapCallableTy} {a1 b1 a2 b2 : Ty}
    (h1 : tyCov η a1 b1) (h2 : tyCov η a2 b2) :
    tyCov η (a1 ++ a2) (b1 ++ b2) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, hb, hac⟩ := h1 a ha
    exact ⟨b, List.mem_append.mpr (Or.inl hb), hac⟩
  · obtain ⟨b, hb, hac⟩ := h2 a ha
    exact ⟨b, List.mem_append.mpr (Or.inr hb), hac⟩

theorem stackCov_take : ∀ {σ' σ : List Ty} (n : Nat) {η : HeapCallableTy},
    stackCov η σ' σ → stackCov η (σ'.take n) (σ.take n)
  | _, _, 0, _, _ => True.intro
  | [], [], _ + 1, _, _ => True.intro
  | a' :: σ', a :: σ, n + 1, η, h => by
      exact ⟨h.1, stackCov_take n h.2⟩
termination_by σ' => sizeOf σ'
decreasing_by all_goals simp_wf <;> omega

/-- The bool class atom is deeply pure. -/
theorem pureAtomDeep_bool : pureAtomDeep (.anyValue .bool) := trivial

/-- meetAtom preserves full atom coverage. -/
theorem atomCov_meet {η : HeapCallableTy} {a' a b : VTy}
    (hac : atomCov η a' a) {m' : VTy} (hm' : meetAtom a' b = some m') :
    ∃ m, meetAtom a b = some m ∧ atomCov η m' m := by
  have hle := atomCov_tmoves hac
  cases a' with
  | complN p | complT =>
      simp only [meetAtom] at hm'
      exact absurd hm' (by simp)
  | notPresent =>
      cases a with
      | notPresent =>
          cases b with
          | notPresent =>
              simp only [meetAtom, Option.some.injEq] at hm'
              subst hm'
              exact ⟨.notPresent, rfl, atomCov_refl η _⟩
          | complN q | complT | anyValue _ | isValue _ | desc _ =>
              simp only [meetAtom] at hm'
              exact absurd hm' (by simp)
      | complN q | complT | anyValue _ | isValue _ | desc _ =>
          simp [tmovesV] at hle
  | anyValue c' =>
      cases a with
      | anyValue c =>
          have hc : c' = c := by
            simp only [tmovesV, decide_eq_true_eq] at hle
            exact hle
          subst hc
          cases b with
          | anyValue c2 =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hcc =>
                  rw [if_pos hcc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.anyValue c', rfl, atomCov_refl η _⟩
              · exact absurd hm' (by simp)
          | isValue v =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hcc =>
                  rw [if_pos hcc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.isValue v, rfl, atomCov_refl η _⟩
              · exact absurd hm' (by simp)
          | desc fs =>
              cases c' with
              | desc =>
                  simp only [meetAtom, Option.some.injEq] at hm' ⊢
                  subst hm'
                  exact ⟨.desc fs, rfl, atomCov_refl η _⟩
              | undef | null | bool | num | str | obj _ | list =>
                  simp only [meetAtom] at hm'
                  exact absurd hm' (by simp)
          | complN q | complT | notPresent =>
              simp only [meetAtom] at hm'
              exact absurd hm' (by simp)
      | complN q | complT | isValue _ | desc _ | notPresent =>
          simp [tmovesV] at hle
  | isValue v =>
      cases a with
      | isValue w =>
          have hvw : v = w := by
            simp only [tmovesV] at hle
            exact beq_iff_eq.mp hle
          subst hvw
          cases b with
          | isValue u =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hcc =>
                  rw [if_pos hcc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.isValue v, rfl, atomCov_refl η _⟩
              · exact absurd hm' (by simp)
          | anyValue c =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hcc =>
                  rw [if_pos hcc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.isValue v, rfl, atomCov_refl η _⟩
              · exact absurd hm' (by simp)
          | complN q | complT | desc _ | notPresent =>
              simp only [meetAtom] at hm'
              exact absurd hm' (by simp)
      | anyValue c =>
          have hc : tagOf v = c := by
            simp only [tmovesV, decide_eq_true_eq] at hle
            exact hle
          cases b with
          | isValue u =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hvu =>
                  have hvu' : v = u := beq_iff_eq.mp hvu
                  subst hvu'
                  rw [if_pos hc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.isValue v, rfl, atomCov_refl η _⟩
              · exact absurd hm' (by simp)
          | anyValue c2 =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hc2 =>
                  have hcc : c = c2 := hc.symm.trans hc2
                  rw [if_pos hcc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.anyValue c, rfl, hac⟩
              · exact absurd hm' (by simp)
          | complN q | complT | desc _ | notPresent =>
              simp only [meetAtom] at hm'
              exact absurd hm' (by simp)
      | complN q | complT | desc _ | notPresent =>
          simp [tmovesV] at hle
  | desc fs =>
      cases a with
      | desc fs2 =>
          have hfs : fs = fs2 := by
            simp only [tmovesV, decide_eq_true_eq] at hle
            exact hle
          subst hfs
          cases b with
          | desc fs3 =>
              simp only [meetAtom] at hm' ⊢
              split at hm'
              · next hcc =>
                  rw [if_pos hcc]
                  simp only [Option.some.injEq] at hm'
                  subst hm'
                  exact ⟨.desc fs, rfl, atomCov_refl η _⟩
              · exact absurd hm' (by simp)
          | anyValue c2 =>
              cases c2 with
              | desc =>
                  simp only [meetAtom, Option.some.injEq] at hm' ⊢
                  subst hm'
                  exact ⟨.desc fs, rfl, atomCov_refl η _⟩
              | undef | null | bool | num | str | obj _ | list =>
                  simp only [meetAtom] at hm'
                  exact absurd hm' (by simp)
          | complN q | complT | isValue _ | notPresent =>
              simp only [meetAtom] at hm'
              exact absurd hm' (by simp)
      | anyValue c =>
          cases c with
          | desc =>
              cases b with
              | desc fs2 =>
                  simp only [meetAtom] at hm' ⊢
                  split at hm'
                  · next hff =>
                      subst hff
                      simp only [Option.some.injEq] at hm'
                      subst hm'
                      exact ⟨.desc fs, rfl, atomCov_refl η _⟩
                  · exact absurd hm' (by simp)
              | anyValue c2 =>
                  cases c2 with
                  | desc =>
                      simp only [meetAtom, Option.some.injEq] at hm' ⊢
                      subst hm'
                      exact ⟨.anyValue .desc, rfl, hac⟩
                  | undef | null | bool | num | str | obj _ | list =>
                      simp only [meetAtom] at hm'
                      exact absurd hm' (by simp)
              | complN q | complT | isValue _ | notPresent =>
                  simp only [meetAtom] at hm'
                  exact absurd hm' (by simp)
          | undef | null | bool | num | str | obj _ | list =>
              simp [tmovesV] at hle
      | complN q | complT | isValue _ | notPresent =>
          simp [tmovesV] at hle

theorem meetTy_tyCov {η : HeapCallableTy} {S' S T : Ty}
    (hcov : ∀ a' ∈ S', ∃ a ∈ S, atomCov η a' a) :
    tyCov η (meetTy S' T) (meetTy S T) := by
  intro m' hm'
  simp only [meetTy, List.mem_flatMap] at hm' ⊢
  obtain ⟨a', ha', b, hb, hmem⟩ := hm'
  cases hmeet : meetAtom a' b with
  | none =>
      exfalso
      rw [hmeet] at hmem
      cases hmem
  | some w =>
      rw [hmeet] at hmem
      have hwm : m' = w := by simpa using hmem
      subst hwm
      obtain ⟨a, ha, hac⟩ := hcov a' ha'
      obtain ⟨m, hm, hmac⟩ := atomCov_meet hac hmeet
      exact ⟨m, ⟨a, ha, ⟨b, hb, by
        rw [hm]; exact List.mem_singleton.mpr rfl⟩⟩, hmac⟩

/-- removeAtom is coverage-covariant. -/
theorem removeAtom_tyCov {η : HeapCallableTy} {a' a : VTy}
    (hac : atomCov η a' a) (T : Ty) : ∀ x' ∈ removeAtom a' T,
    ∃ x ∈ removeAtom a T, atomCov η x' x := by
  have haa := atomCov_tmoves hac
  intro x' hx'
  cases hf' : T.any (fun c => tmovesV a' c) with
  | true =>
      simp only [removeAtom, hf', reduceIte] at hx'
      cases hx'
  | false =>
      have hbf : T.any (fun c => tmovesV a c) = Bool.false := by
        cases hbf : T.any (fun c => tmovesV a c) with
        | true =>
            exfalso
            obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hbf
            rw [List.any_eq_true.mpr ⟨c, hc1, tmovesV_trans haa hc2⟩]
              at hf'
            exact Bool.noConfusion hf'
        | false => rfl
      cases hb'eq : isBoolClass a' with
      | true =>
          have ha'cl : a' = .anyValue .bool := isBoolClass_inv hb'eq
          rw [ha'cl] at haa hx'
          have hbl : a = .anyValue .bool := boolClass_cover haa
          rw [hbl]
          exact ⟨x', hx', atomCov_refl η _⟩
      | false =>
          simp only [removeAtom, hf', hb'eq] at hx'
          simp at hx'
          obtain rfl : x' = a' := hx'
          cases hbeq : isBoolClass a with
          | false =>
              refine ⟨a, ?_, hac⟩
              simp only [removeAtom, hbf, hbeq] at ⊢
              simp
          | true =>
              have hbl : a = .anyValue .bool := isBoolClass_inv hbeq
              rw [hbl] at haa hbf ⊢
              rcases covers_boolClass haa with rfl | rfl | rfl
              · exact absurd hb'eq (by simp [isBoolClass])
              · by_cases hc : T.any (isBoolSing Bool.true) = Bool.true
                · exfalso
                  rw [List.any_eq_true.mpr ⟨_, T_has_sing T Bool.true hc,
                    tmovesV_refl _⟩] at hf'
                  exact Bool.noConfusion hf'
                · by_cases h2 : T.any (isBoolSing Bool.false) = Bool.true
                  · refine ⟨VTy.isValue (.boolean Bool.true), ?_,
                      atomCov_refl η _⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.1
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_neg hc,
                      if_pos h2]
                    exact List.mem_singleton.mpr rfl
                  · refine ⟨.anyValue .bool, ?_,
                      atomCov_of_pure_cover η haa pureAtomDeep_bool⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.1
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_neg hc,
                      if_neg h2]
                    exact List.mem_singleton.mpr rfl
              · by_cases hc : T.any (isBoolSing Bool.false) = Bool.true
                · exfalso
                  rw [List.any_eq_true.mpr ⟨_, T_has_sing T Bool.false hc,
                    tmovesV_refl _⟩] at hf'
                  exact Bool.noConfusion hf'
                · by_cases h1 : T.any (isBoolSing Bool.true) = Bool.true
                  · refine ⟨VTy.isValue (.boolean Bool.false), ?_,
                      atomCov_refl η _⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.2
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_pos h1]
                    exact List.mem_singleton.mpr rfl
                  · refine ⟨.anyValue .bool, ?_,
                      atomCov_of_pure_cover η haa pureAtomDeep_bool⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.2
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_neg h1,
                      if_neg hc]
                    exact List.mem_singleton.mpr rfl

theorem removeTy_tyCov {η : HeapCallableTy} {t' t T : Ty}
    (hcov : ∀ a' ∈ t', ∃ a ∈ t, atomCov η a' a) :
    tyCov η (removeTy t' T) (removeTy t T) := by
  intro x' hx'
  simp only [removeTy, List.mem_flatMap] at hx' ⊢
  obtain ⟨a', ha', hxm⟩ := hx'
  obtain ⟨a, ha, haa⟩ := hcov a' ha'
  obtain ⟨x, hx, hxx⟩ := removeAtom_tyCov haa T x' hxm
  exact ⟨x, ⟨a, ha, hx⟩, hxx⟩

/-- payloadsOf preserves atom coverage (through complN payloads). -/
theorem payloadsOf_tyCov {η : HeapCallableTy} {t' t : Ty}
    (hcov : tyCov η t' t) :
    tyCov η (payloadsOf t') (payloadsOf t) := by
  intro p' hp'
  simp only [payloadsOf, List.mem_flatMap] at hp' ⊢
  obtain ⟨a', ha', hmem'⟩ := hp'
  obtain ⟨a, ha, hac⟩ := hcov a' ha'
  cases a with
  | complN q =>
      refine ⟨q, ⟨.complN q, ha, by simp⟩, ?_⟩
      cases a' with
      | complN r =>
          have heq : p' = r := by simpa using hmem'
          subst heq
          exact atomCov_pay hac
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          have hn : p' ∈ ([] : Ty) := hmem'
          exact absurd hn (by simp)
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      cases a' with
      | complN r => exact absurd (atomCov_tmoves hac) (by simp [tmovesV])
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          have hn : p' ∈ ([] : Ty) := hmem'
          exact absurd hn (by simp)

/-- payloadOf is coverage-covariant on covered slots. -/
theorem payloadOf_tyCov {η : HeapCallableTy} {t' t : Ty}
    (hcov : tyCov η t' t) (hle : slotLe t' t) {ps : Ty}
    (hp : payloadOf t = some ps) : ∃ ps', payloadOf t' = some ps'
      ∧ tyCov η ps' ps := by
  have hpure : ∀ a ∈ t, ∃ p, a = .complN p :=
    payloadOf_pure t ps hp
  have hne : t ≠ [] := by
    intro hc
    subst hc
    simp [payloadOf] at hp
  rw [payloadOf_eq t hpure hne] at hp
  simp only [Option.some.injEq] at hp
  subst hp
  have hne' : t' ≠ [] := fun hc => hle.2 hne hc
  have hpure' : ∀ a' ∈ t', ∃ p, a' = .complN p := by
    intro a' ha'
    obtain ⟨a, ha, hac⟩ := hcov a' ha'
    obtain ⟨q, hq⟩ := hpure a ha
    rw [hq] at hac
    have h1 := atomCov_tmoves hac
    cases a' with
    | complN p' => exact ⟨p', rfl⟩
    | complT | anyValue _ | isValue _ | desc _ | notPresent =>
        simp [tmovesV] at h1
  refine ⟨payloadsOf t', payloadOf_eq t' hpure' hne', ?_⟩
  exact payloadsOf_tyCov hcov

/-- bareOf preserves coverage (through the complN wrap). -/
theorem bareOf_tyCov {η : HeapCallableTy} {t' t : Ty}
    (hcov : tyCov η t' t) {bs : Ty} (hb : bareOf t = some bs) :
    bareOf t' = some t' ∧ tyCov η (t'.map VTy.complN) (bs.map VTy.complN) := by
  have hpure := bareOf_pure t bs hb
  have hbs : bs = t := by
    have hs := bareOf_eq_self (t := t) hpure
    rw [hs] at hb
    simp only [Option.some.injEq] at hb
    exact hb.symm
  subst hbs
  have hpure' : ∀ a' ∈ t', isBareVTy a' = Bool.true := by
    intro a' ha'
    obtain ⟨a, ha, hac⟩ := hcov a' ha'
    exact isBareVTy_of_cover (hpure a ha) (atomCov_tmoves hac)
  refine ⟨bareOf_eq_self hpure', ?_⟩
  intro b hbm
  simp only [List.mem_map] at hbm
  obtain ⟨a', ha', rfl⟩ := hbm
  obtain ⟨a, ha, hac⟩ := hcov a' ha'
  exact ⟨.complN a, by simp [ha], atomCov_complN_of hac⟩

theorem payloadOf_eq' {t ps : Ty} (hp : payloadOf t = some ps) :
    ps = payloadsOf t ∧ t ≠ [] := by
  have hpure := payloadOf_pure t ps hp
  have hne : t ≠ [] := by
    intro hc
    subst hc
    simp [payloadOf] at hp
  rw [payloadOf_eq t hpure hne] at hp
  simp only [Option.some.injEq] at hp
  exact ⟨hp.symm, hne⟩

theorem leTy_cov : ∀ {ts' ts ps : List Ty}, slotsLe ts' ts →
    leTy ts ps = Bool.true → leTy ts' ps = Bool.true := by
  intro ts' ts ps
  induction ts' generalizing ts ps with
  | nil =>
      intro hs hle
      cases ts with
      | nil => cases ps <;> simp [leTy] at hle ⊢ <;> exact hle
      | cons t ts1 => exact absurd hs (by simp [slotsLe])
  | cons t' ts1' ih =>
      intro hs hle
      cases ts with
      | nil => exact absurd hs (by simp [slotsLe])
      | cons t ts1 =>
          obtain ⟨hslot, hs1⟩ := hs
          cases ps with
          | nil => simp [leTy] at hle
          | cons p ps1 =>
              simp only [leTy] at hle ⊢
              obtain ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _) |>.mp hle
              exact (Bool.and_eq_true _ _) |>.mpr ⟨tmoves_trans hslot.1 hp1, ih hs1 hp2⟩

/-- A boolean singleton is covered by the bool class. -/
theorem atomCov_boolSing_class {η : HeapCallableTy} {b : Bool} :
    atomCov η (.isValue (.boolean b)) (.anyValue .bool) :=
  atomCov_of_pure_cover η (by simp [tmovesV, tagOf]) pureAtomDeep_bool

/-- Normalization (exact object locations through η) preserves
    coverage. -/
theorem normalizeAtom_cov {η : HeapCallableTy} : ∀ {a' a : VTy},
    atomCov η a' a → atomCov η (normalizeAtom η a') (normalizeAtom η a)
  | .complN p, a, hac => by
      have hle := atomCov_tmoves hac
      cases a with
      | complN q =>
          simp only [normalizeAtom]
          exact atomCov_complN_of (normalizeAtom_cov (atomCov_pay hac))
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp [tmovesV] at hle
  | .complT, a, hac => by
      have hle := atomCov_tmoves hac
      cases a with
      | complT =>
          simp only [normalizeAtom]
          exact ⟨hle, atomCov_dec hac, True.intro⟩
      | complN q | anyValue _ | isValue _ | desc _ | notPresent =>
          simp [tmovesV] at hle
  | .anyValue _, a, hac => by
      have hle := atomCov_tmoves hac
      cases a with
      | anyValue _ =>
          simp only [normalizeAtom]
          exact ⟨hle, atomCov_dec hac, True.intro⟩
      | complN q | complT | isValue _ | desc _ | notPresent =>
          simp [tmovesV] at hle
  | .desc _, a, hac => by
      have hle := atomCov_tmoves hac
      cases a with
      | desc _ =>
          simp only [normalizeAtom]
          exact ⟨hle, atomCov_dec hac, True.intro⟩
      | anyValue c =>
          cases c with
          | desc =>
              simp only [normalizeAtom]
              exact ⟨hle, atomCov_dec hac, True.intro⟩
          | undef | null | bool | num | str | obj _ | list =>
              simp [tmovesV] at hle
      | complN q | complT | isValue _ | notPresent =>
          simp [tmovesV] at hle
  | .notPresent, a, hac => by
      have hle := atomCov_tmoves hac
      cases a with
      | notPresent =>
          simp only [normalizeAtom]
          exact ⟨hle, atomCov_dec hac, True.intro⟩
      | complN q | complT | anyValue _ | isValue _ | desc _ =>
          simp [tmovesV] at hle
  | .isValue v, a, hac => by
      have hle := atomCov_tmoves hac
      cases v with
      | obj loc =>
          cases a with
          | complN q | complT | desc _ | notPresent => simp [tmovesV] at hle
          | anyValue c =>
              cases c with
              | obj b =>
                  cases b with
                  | false =>
                      have hdec := atomCov_dec hac "IsCallable" (isCallableAtom η)
                        (by simp [predDecide])
                      simp only [isCallableAtom] at hdec
                      simp only [normalizeAtom]
                      rw [hdec]
                      exact atomCov_refl η _
                  | true => simp [tmovesV, tagOf] at hle
              | undef | null | bool | num | str | list | desc =>
                  simp [tmovesV, tagOf] at hle
          | isValue w =>
              cases w with
              | obj loc2 =>
                  simp only [tmovesV] at hle
                  have h12 : loc = loc2 :=
                    beq_iff_eq.mp (beq_iff_eq.mp hle)
                  subst h12
                  simp only [normalizeAtom]
                  exact atomCov_refl η _
              | undefined | null | boolean _ | number _ | str _ | listV _
                | descV _ | compl _ _ => simp [tmovesV] at hle
      | undefined | null | boolean _ | number _ | str _ | listV _
        | descV _ | compl _ _ =>
          cases a with
          | isValue w =>
              cases w with
              | obj loc2 => simp [tmovesV] at hle
              | undefined | null | boolean _ | number _ | str _ | listV _
                | descV _ | compl _ _ =>
                  simp only [normalizeAtom]
                  exact hac
          | anyValue _ =>
              simp only [normalizeAtom]
              exact hac
          | complN q | complT | desc _ | notPresent =>
              simp [tmovesV] at hle
termination_by a' => sizeOf a'
decreasing_by all_goals simp_wf <;> omega

theorem normalizeTy_cov {η : HeapCallableTy} {t' t : Ty}
    (hcov : tyCov η t' t) :
    tyCov η (normalizeTy η t') (normalizeTy η t) := by
  intro b hb
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hb
  obtain ⟨a, ha, hac⟩ := hcov a' ha'
  exact ⟨normalizeAtom η a,
    List.mem_map.mpr ⟨a, ha, rfl⟩, normalizeAtom_cov hac⟩

theorem terminal_markThrow (sigs : SigTable) (ex : Expr) (res : TCResult) :
    (match markThrow sigs ex res with
      | .flows fb => partialTerminal fb = Bool.true
      | _ => False) ↔
      (match res with
        | .flows fb => partialTerminal fb = Bool.true
        | _ => False) := by
  cases res with
  | flows fb => simp [markThrow, partialTerminal]
  | reject s why => exact Iff.rfl

theorem typeOfE_cov (sigs : SigTable) (Γ' Γ : TyEnv) {η : HeapCallableTy} :
    ∀ (e : Expr), envLe Γ' Γ → envCov η Γ' Γ →
      ∀ t, typeOfE sigs Γ e = some t →
        ∃ t', typeOfE sigs Γ' e = some t' ∧ slotLe t' t
          ∧ tyCov η t' t := by
  intro e
  induction e using typeOfE.induct (sigs := sigs) (Γ := Γ)
    (motive1 := fun es => envLe Γ' Γ → envCov η Γ' Γ →
      ∀ ts, typesOf sigs Γ es = some ts →
        ∃ ts', typesOf sigs Γ' es = some ts' ∧ slotsLe ts' ts
          ∧ stackCov η ts' ts) with
  | case1 =>
      rename_i _ ts ht
      simp only [typesOf] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      exact ⟨[], by simp [typesOf], True.intro, True.intro⟩

  | case2 =>
      rename_i x xs t0 ts0 hxs hx ih2 ih1 hle hcov ts ht
      simp only [typesOf, hx, hxs, Option.some.injEq] at ht
      subst ht
      obtain ⟨tx', htx', hslotx, htxc⟩ := ih2 hle hcov t0 hx
      obtain ⟨txs', htxs', hslotxs, htxsc⟩ := ih1 hle hcov ts0 hxs
      exact ⟨tx' :: txs', by
        simp only [typesOf, htx', htxs'], ⟨hslotx, hslotxs⟩, ⟨htxc, htxsc⟩⟩

  | case3 =>
      rename_i x xs hcontra ih2 ih1 hle hcov ts ht
      exfalso
      cases hx : typeOfE sigs Γ x with
      | none =>
          rw [show typesOf sigs Γ (x :: xs) = none from by
            simp only [typesOf, hx]] at ht
          simp at ht
      | some tx =>
          cases hxs : typesOf sigs Γ xs with
          | none =>
              rw [show typesOf sigs Γ (x :: xs) = none from by
                simp only [typesOf, hx, hxs]] at ht
              simp at ht
          | some txs =>
              rw [show typesOf sigs Γ (x :: xs) = some (tx :: txs) from by
                simp only [typesOf, hx, hxs]] at ht
              simp only [Option.some.injEq] at ht
              subst ht
              exact hcontra tx txs hx hxs

  | case4 =>
      rename_i x
      intro hle hcov t ht
      simp only [typeOfE] at ht
      obtain ⟨t', ht', hle', hne'⟩ := envLe_lookup_cov_full hle ht
      obtain ⟨t2, ht2, htcov⟩ := hcov x t' ht'
      rw [ht] at ht2
      have h2e : t2 = t := by simpa using ht2.symm
      subst h2e
      exact ⟨t', by simp only [typeOfE]; exact ht', ⟨hle', hne'⟩, htcov⟩

  | case5 =>
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE] at ht ⊢
      exact ht

    | case6 =>
      rename_i vs hall
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE, hall, if_pos rfl] at ht ⊢
      exact ht

  | case7 =>
      rename_i vs hball
      intro _ _ t ht
      have hnone : typeOfE sigs Γ (Expr.const (JSValue.listV vs)) = none := by
        rw [typeOfE, if_neg hball]
      rw [hnone] at ht
      exact absurd ht (by simp)

  | case8 =>
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE] at ht ⊢
      exact ht

  | case9 =>
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE] at ht ⊢
      exact ht

  | case10 =>
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE] at ht ⊢
      exact ht

  | case11 =>
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE] at ht ⊢
      exact ht

  | case12 =>
      intro _ _ t ht
      refine ⟨t, ?_, slotLe_refl t, tyCov_refl _ t⟩
      simp only [typeOfE] at ht ⊢
      exact ht

  | case13 =>
      rename_i e ps hps ih
      intro hle hcov t ht
      simp only [typeOfE, hps] at ht
      cases hpay : payloadOf ps with
      | none => rw [hpay] at ht; simp at ht
      | some psv =>
          rw [hpay] at ht
          simp only [Option.some.injEq] at ht
          subst ht
          obtain ⟨ps', hps', hslot, hpscov⟩ := ih hle hcov ps hps
          obtain ⟨t', ht', hslot'⟩ := payloadOf_cov hslot hpay
          obtain ⟨t2, ht2, htcov'⟩ := payloadOf_tyCov hpscov hslot hpay
          have htcov'' : tyCov η t' psv :=
            (Option.some.inj (ht2.symm.trans ht')) ▸ htcov'
          exact ⟨t', by simp only [typeOfE, hps', ht'], hslot', htcov''⟩

  | case14 =>
      rename_i e hnone ih
      intro _ _ t ht
      simp only [typeOfE, hnone] at ht
      exact absurd ht (by simp)

  | case15 =>
      rename_i e ps hps ih
      intro hle hcov t ht
      simp only [typeOfE, hps] at ht
      cases hb : bareOf ps with
      | none => rw [hb] at ht; simp at ht
      | some bs =>
          rw [hb] at ht
          simp only [Option.map_some, Option.some.injEq] at ht
          subst ht
          obtain ⟨ps', hps', hslot, hpscov⟩ := ih hle hcov ps hps
          obtain ⟨hb', hbs'⟩ := bareOf_cov hslot hb
          obtain ⟨-, hbcov⟩ := bareOf_tyCov hpscov hb
          exact ⟨ps'.map VTy.complN, by
            simp only [typeOfE, hps', hb', Option.map_some],
            complN_map_cov hbs', hbcov⟩

  | case16 =>
      rename_i e hnone ih
      intro _ _ t ht
      simp only [typeOfE, hnone] at ht
      exact absurd ht (by simp)

  | case17 =>
      rename_i f as ps snd hsig ts hts hguard ih1
      intro hle hcov t ht
      simp only [typeOfE, hsig, hts] at ht
      rw [if_pos hguard] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨ts', hts', hslots, -⟩ := ih1 hle hcov ts hts
      have hguard' : (leTy ts' ps || as.length == ps.length - 1
          && leTy ts' ps.dropLast) = Bool.true := by
        rw [Bool.or_eq_true] at hguard
        cases hguard with
        | inl hA =>
            have h1 : leTy ts' ps = Bool.true := leTy_cov hslots hA
            simp only [h1, Bool.true_or]
        | inr hB =>
            rw [Bool.and_eq_true] at hB
            obtain ⟨hlen, hdl⟩ := hB
            have h2 : leTy ts' ps.dropLast = Bool.true := leTy_cov hslots hdl
            simp only [hlen, h2, Bool.and_true, Bool.true_and, Bool.or_true]
      exact ⟨complPayload snd, by
        simp only [typeOfE, hsig, hts', if_pos hguard'], slotLe_refl _,
        tyCov_refl _ _⟩

  | case18 =>
      rename_i f as ps snd hsig ts hts hguard ih1
      intro _ _ t ht
      rw [show typeOfE sigs Γ (.call f as) = none from by
        simp only [typeOfE, hsig, hts, if_neg hguard]] at ht
      exact absurd ht (by simp)

  | case19 =>
      rename_i f as ps snd hsig hnone ih1
      intro _ _ t ht
      rw [show typeOfE sigs Γ (.call f as) = none from by
        simp only [typeOfE, hsig, hnone]] at ht
      exact absurd ht (by simp)

  | case20 =>
      rename_i f as hsig
      intro _ _ t ht
      simp only [typeOfE, hsig] at ht
      exact absurd ht (by simp)

  | case21 =>
      rename_i nm recv args k harity hguard ih2 ih1
      intro hle hcov t ht
      rw [Bool.and_eq_true] at hguard
      obtain ⟨hAB, h3⟩ := hguard
      rw [Bool.and_eq_true] at hAB
      obtain ⟨h1, h2⟩ := hAB
      cases hrecv : typeOfE sigs Γ recv with
      | none => rw [hrecv] at h2; simp at h2
      | some tr =>
          rw [hrecv] at h2
          simp only at h2
          obtain ⟨tr', htr', hslotr, -⟩ := ih2 hle hcov tr hrecv
          have h2' : (match typeOfE sigs Γ' recv with
              | some t2 => tmoves t2 objT
              | none => Bool.false) = Bool.true := by
            rw [htr']
            exact tmoves_trans hslotr.1 h2
          have htr'move : tmoves tr' objT = Bool.true :=
            tmoves_trans hslotr.1 h2
          have h3' : (typesOf sigs Γ' args).isSome = Bool.true := by
            cases hc : typesOf sigs Γ args with
            | none => rw [hc] at h3; simp at h3
            | some sv =>
                obtain ⟨sv', hsv', _⟩ := ih1 hle hcov sv hc
                rw [hsv']
                rfl
          have hguard' : ((args.length == k &&
              (match typeOfE sigs Γ' recv with
              | some t2 => tmoves t2 objT
              | none => Bool.false)) && (typesOf sigs Γ' args).isSome)
              = Bool.true :=
            by
              simp only [htr', htr'move, h1, h3', Bool.true_and, Bool.and_true]
          simp only [typeOfE, harity] at ht
          rw [if_pos (by
            simp only [hrecv, h1, h2, h3, Bool.true_and, Bool.and_true])] at ht
          simp only [Option.some.injEq] at ht
          subst ht
          refine ⟨mopPayload nm, ?_, slotLe_refl _, tyCov_refl _ _⟩
          rw [show typeOfE sigs Γ' (Expr.imeth nm recv args)
              = some (mopPayload nm) from by
            simp only [typeOfE, harity, htr', htr'move, h1, h3',
              Bool.true_and, Bool.and_true, if_true]]

  | case22 =>
      rename_i nm recv args k harity hguard ih2 ih1
      intro _ _ t ht
      simp only [typeOfE, harity] at ht
      rw [if_neg hguard] at ht
      exact absurd ht (by simp)

  | case23 =>
      rename_i nm recv args hnone
      intro _ _ t ht
      simp only [typeOfE, hnone] at ht
      exact absurd ht (by simp)

  | case24 =>
      rename_i nm x hval ps1 hx1 ps hpay ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hval, hx1, hpay] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨ps1', hx1', hslot, hps1cov⟩ := ih hle hcov ps1 hx1
      obtain ⟨ps', hpay', hslot'⟩ := payloadOf_cov hslot hpay
      obtain ⟨ps2, hpay2, hpc'⟩ := payloadOf_tyCov hps1cov hslot hpay
      have hpc'' : tyCov η ps' ps :=
        (Option.some.inj (hpay2.symm.trans hpay')) ▸ hpc'
      exact ⟨ps', by
        simp only [typeOfE, if_pos hval, hx1', hpay'], hslot', hpc''⟩

  | case25 =>
      rename_i nm x hval ps1 hx1 hpnone ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hval, hx1, hpnone] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨ps1', hx1', hslot, hps1cov⟩ := ih hle hcov ps1 hx1
      have hmopne : mopPayload nm ≠ [] := by
        have hv : nm = "Value" := beq_iff_eq.mp hval
        subst hv
        have hmp : mopPayload "Value" = langT := rfl
        intro hc
        rw [hmp] at hc
        simp [langT, anyOf, langTags] at hc
      cases hpay' : payloadOf ps1' with
      | some ps' =>
          obtain ⟨heq, hne1'⟩ := payloadOf_eq' hpay'
          have hpure1' := payloadOf_pure ps1' ps' hpay'
          refine ⟨ps', by
            simp only [typeOfE, if_pos hval, hx1', hpay'], ?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · rw [heq]
              unfold tyLe tmoves
              simp only [List.all_eq_true, List.any_eq_true, List.mem_append]
              intro a ha
              obtain ⟨b, hb, hab⟩ := payloadsOf_cov (tyLe_cov_atoms hslot.1) a
                (heq ▸ ha)
              exact ⟨b, Or.inl hb, hab⟩
            · intro _
              rw [heq]
              exact payloadsOf_ne hne1' hpure1'
          · rw [heq]
            intro a ha
            obtain ⟨b, hb, hab⟩ := payloadsOf_tyCov hps1cov a ha
            exact ⟨b, List.mem_append.mpr (Or.inl hb), hab⟩
      | none =>
          refine ⟨payloadsOf ps1' ++ mopPayload nm, by
            simp only [typeOfE, if_pos hval, hx1', hpay'], ?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · unfold tyLe tmoves
              simp only [List.all_eq_true, List.any_eq_true, List.mem_append]
              intro a ha
              rcases ha with h | h
              · obtain ⟨b, hb, hab⟩ :=
                  payloadsOf_cov (tyLe_cov_atoms hslot.1) a h
                exact ⟨b, Or.inl hb, hab⟩
              · exact ⟨a, Or.inr h, tmovesV_refl a⟩
            · intro _
              intro hnil
              cases hpl : payloadsOf ps1' with
              | cons y ys => rw [hpl] at hnil; simp at hnil
              | nil =>
                  rw [hpl] at hnil
                  simp only [List.nil_append] at hnil
                  exact hmopne hnil
          · exact tyCov_append (payloadsOf_tyCov hps1cov) (tyCov_refl _ _)

  | case26 =>
      rename_i nm x hval hnone ih
      intro _ _ t ht
      simp only [typeOfE, if_pos hval, hnone] at ht
      exact absurd ht (by simp)

  | case27 =>
      rename_i nm x hnv hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_neg hnv, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨mopPayload nm, by
        simp only [typeOfE, if_neg hnv, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case28 =>
      rename_i nm x hnv hnone ih
      intro _ _ t ht
      simp only [typeOfE, if_neg hnv] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case29 =>
      rename_i es hsame ih1
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨ts, hts⟩ : ∃ ts, typesOf sigs Γ es = some ts := by
        cases hc : typesOf sigs Γ es with
        | none => rw [hc] at hsame; simp at hsame
        | some ts => exact ⟨ts, rfl⟩
      have hall : ts.all (fun t => tmoves t anyT) = Bool.true := by
        have := (Bool.and_eq_true_iff.mp hsame).2
        simpa [hts] using this
      obtain ⟨ts', hts', hslots, -⟩ := ih1 hle hcov ts hts
      have hissome' : (typesOf sigs Γ' es).isSome = Bool.true := by
        rw [hts']; rfl
      have hall' : ts'.all (fun t => tmoves t anyT) = Bool.true := by
        rw [List.all_eq_true]
        intro t' ht'
        obtain ⟨t, htm, hle'⟩ := slotsLe_mem hslots t' ht'
        rw [List.all_eq_true] at hall
        exact tmoves_trans hle' (hall t htm)
      refine ⟨[.anyValue .list], ?_, slotLe_refl _, tyCov_refl _ _⟩
      simp only [typeOfE, hts']
      exact if_pos (Bool.and_eq_true_iff.mpr ⟨rfl, hall'⟩)

  | case30 =>
      rename_i es hnone ih1
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case31 =>
      rename_i x ps hx hobj ih
      intro hle hcov t ht
      simp only [typeOfE, hx, if_pos hobj] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨ps', hx', hslot, -⟩ := ih hle hcov ps hx
      refine ⟨[.isValue (.boolean Bool.true)], ?_, slotLe_refl _,
        tyCov_refl _ _⟩
      simp only [typeOfE, hx']
      rw [if_pos (show tmoves ps' objT = Bool.true
        from tmoves_trans hslot.1 hobj)]

  | case32 =>
      rename_i x ps hx hnobj hf ih
      exfalso
      rw [Bool.and_eq_true] at hf
      obtain ⟨hrne, hpne⟩ := hf
      have hnil : removeTy ps objT = [] := by
        simpa using hrne
      exact absurd (removeTy_nil_imp
        (t := ps) (T := objT) (by
          intro b hb
          simp only [objT, List.mem_cons, List.mem_singleton] at hb
          cases b with
          | isValue v =>
              cases v <;> simp_all
          | _ => simp_all)
        hnil) hnobj

  | case33 =>
      rename_i x ps hx hnobj hnf ih
      intro hle hcov t ht
      simp only [typeOfE, hx, if_neg hnobj, if_neg hnf] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨ps', hx', hslot, -⟩ := ih hle hcov ps hx
      by_cases h1 : tmoves ps' objT = Bool.true
      · refine ⟨[.isValue (.boolean Bool.true)], ?_,
          ⟨isObject_result_le _ (Or.inl rfl), by intro _; simp⟩,
          atomCov_single atomCov_boolSing_class⟩
        simp only [typeOfE, hx']
        rw [if_pos h1]
      · by_cases h2 : (List.isEmpty (removeTy ps' objT)
            && !List.isEmpty ps') = Bool.true
        · refine ⟨[.isValue (.boolean Bool.false)], ?_,
            ⟨isObject_result_le _ (Or.inr (Or.inl rfl)), by intro _; simp⟩,
            atomCov_single atomCov_boolSing_class⟩
          simp only [typeOfE, hx']
          rw [if_neg h1, if_pos h2]
        · refine ⟨[.anyValue .bool], ?_, slotLe_refl _, tyCov_refl _ _⟩
          simp only [typeOfE, hx']
          rw [if_neg h1, if_neg h2]

  | case34 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE, hnone] at ht
      exact absurd ht (by simp)

  | case35 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case36 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case37 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case38 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case39 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case40 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case41 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case42 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case43 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case44 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case45 =>
      rename_i b x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case46 =>
      rename_i b x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case47 =>
      rename_i s x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case48 =>
      rename_i s x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case49 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case50 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case51 =>
      rename_i x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case52 =>
      rename_i x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case53 =>
      rename_i ty x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case54 =>
      rename_i ty x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

  | case55 =>
      rename_i name x hsame ih
      intro hle hcov t ht
      simp only [typeOfE, if_pos hsame] at ht
      simp only [Option.some.injEq] at ht
      subst ht
      have hx' : (typeOfE sigs Γ' x).isSome = Bool.true := by
        cases hc : typeOfE sigs Γ x with
        | none => rw [hc] at hsame; simp at hsame
        | some sv =>
            obtain ⟨sv', hsv', _⟩ := ih hle hcov sv hc
            rw [hsv']
            rfl
      exact ⟨[.anyValue .bool], by
        simp only [typeOfE, if_pos hx'], slotLe_refl _, tyCov_refl _ _⟩

  | case56 =>
      rename_i name x hnone ih
      intro _ _ t ht
      simp only [typeOfE] at ht
      rw [if_neg hnone] at ht
      exact absurd ht (by simp)

/- ## Proof layer X: covariance of one machine step -/

theorem stackLe_take : ∀ {σ' σ : List Ty} (n : Nat),
    stackLe σ' σ → stackLe (σ'.take n) (σ.take n)
  | _, _, 0, _ => True.intro
  | [], [], _, _ => by simp only [List.take_nil]; exact True.intro
  | a' :: σ', a :: σ, n + 1, h => by
      obtain ⟨hslot, hrest⟩ := h
      exact ⟨hslot, stackLe_take n hrest⟩
termination_by σ' => sizeOf σ'
decreasing_by all_goals simp_wf <;> omega

theorem stackLe_drop : ∀ {σ' σ : List Ty} (n : Nat),
    stackLe σ' σ → stackLe (σ'.drop n) (σ.drop n)
  | _, _, 0, _ => by simpa using ‹_›
  | [], [], _, _ => by simp only [List.drop_nil]; exact True.intro
  | a' :: σ', a :: σ, n + 1, h => by
      obtain ⟨-, hrest⟩ := h
      exact stackLe_drop n hrest
termination_by σ' => sizeOf σ'
decreasing_by all_goals simp_wf <;> omega

theorem popTy_cov {T t' t : Ty} {σ' σ : List Ty}
    (hslot : slotLe t' t) (hrest : stackLe σ' σ) {σ0 : List Ty}
    (hp : popTy T (t :: σ) = some σ0) : popTy T (t' :: σ') = some σ' := by
  simp only [popTy] at hp ⊢
  cases hif : tmoves t T with
  | false => rw [hif] at hp; simp at hp
  | true =>
      rw [hif] at hp
      simp only [reduceIte, Option.some.injEq] at hp
      subst hp
      rw [if_pos (show tmoves t' T = Bool.true from
        tmoves_trans hslot.1 hif)]

/-- A one-slot pop that succeeds returns exactly the tail. -/
theorem popTy_cons_some_eq {T t : Ty} {σ r : List Ty}
    (hp : popTy T (t :: σ) = some r) : r = σ := by
  simp only [popTy] at hp
  cases hif : tmoves t T with
  | false => rw [hif] at hp; simp at hp
  | true =>
      rw [hif] at hp
      simp only [reduceIte, Option.some.injEq] at hp
      exact hp.symm

/-- Coverage forces the verdict of a covered slot. -/
theorem tyCov_tmoves {η : HeapCallableTy} {t' t T : Ty}
    (h : tyCov η t' t) (ht : tmoves t T = Bool.true) :
    tmoves t' T = Bool.true := by
  unfold tmoves at ht ⊢
  simp only [List.all_eq_true] at ht ⊢
  intro a' ha'
  obtain ⟨a, ha, hac⟩ := h a' ha'
  have h1 := atomCov_tmoves hac
  obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp (ht a ha)
  exact List.any_eq_true.mpr ⟨b, hb, tmovesV_trans h1 hab⟩

theorem popTy_ty_cov {T t' t : Ty} {σ' σ : List Ty} {η : HeapCallableTy}
    (hcov : stackCov η (t' :: σ') (t :: σ))
    (hp : popTy T (t :: σ) = some σ) :
    popTy T (t' :: σ') = some σ' := by
  have hT : tmoves t T = Bool.true := by
    simp only [popTy] at hp
    cases hif : tmoves t T with
    | false => rw [hif] at hp; simp at hp
    | true => rfl
  have h1 := tyCov_tmoves hcov.1 hT
  simp only [popTy, h1, reduceIte]

theorem popTyN_ty_cov (n : Nat) : ∀ (T : Ty) {η : HeapCallableTy}
    {σ' σ σ0 : List Ty},
    stackCov η σ' σ → popTyN n T σ = some σ0 →
    ∃ σ0', popTyN n T σ' = some σ0' ∧ stackCov η σ0' σ0 := by
  induction n with
  | zero =>
      intro T η σ' σ σ0 hcov hp
      simp only [popTyN] at hp
      cases hp
      exact ⟨σ', rfl, hcov⟩
  | succ m ih =>
      intro T η σ' σ σ0 hcov hp
      cases σ with
      | nil =>
          cases σ' with
          | nil =>
              simp only [popTyN, popTy] at hp
              simp at hp
          | cons a' r' => exact absurd hcov (by simp [stackCov])
      | cons a r =>
          cases σ' with
          | nil => exact absurd hcov (by simp [stackCov])
          | cons a' r' =>
              obtain ⟨hslot1, hrest⟩ := hcov
              cases hpop : popTy T (a :: r) with
              | none => simp only [popTyN, hpop] at hp; simp at hp
              | some mid =>
                  have hmr : mid = r := popTy_cons_some_eq hpop
                  subst hmr
                  have hpop' : popTy T (a' :: r') = some r' :=
                    popTy_ty_cov (η := η) ⟨hslot1, hrest⟩ hpop
                  simp only [popTyN, hpop, reduceIte] at hp
                  obtain ⟨mid', hp', hle'⟩ := ih T hrest hp
                  exact ⟨mid', by
                    simp only [popTyN, hpop', hp', reduceIte], hle'⟩

/-- Characterize a successful unwrap: the payloads are exactly the
    complN atoms of the slot (order aside). -/
theorem unwrapSlot_char : ∀ (t ps : Ty), unwrapSlot t = some ps →
    (∀ p ∈ ps, VTy.complN p ∈ t) ∧
    (∀ c ∈ t, ∃ q, c = VTy.complN q ∧ q ∈ ps)
  | [], ps, hu => by
      simp only [unwrapSlot, Option.some.injEq] at hu
      subst hu
      exact ⟨(by intro p hp; cases hp), (by intro c hc; cases hc)⟩
  | .complN p :: r, ps, hu => by
      simp only [unwrapSlot] at hu
      cases hr : unwrapSlot r with
      | none => rw [hr] at hu; simp at hu
      | some rs =>
          rw [hr, Option.map_some, Option.some.injEq] at hu
          subst hu
          obtain ⟨ih1, ih2⟩ := unwrapSlot_char r rs hr
          constructor
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with hq | hq
            · subst hq; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih1 q hq)
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with hc | hc
            · subst hc
              exact ⟨p, rfl, by simp⟩
            · obtain ⟨q, hq1, hq2⟩ := ih2 c hc
              exact ⟨q, hq1, by simp [hq2]⟩
  | .complT :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .anyValue c :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .isValue v :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .desc fs :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .notPresent :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction

/-- A failed unwrap on a nonempty slot leaves a non-complN atom. -/
theorem unwrapSlot_none_mem : ∀ (t : Ty), unwrapSlot t = none → t ≠ [] →
    ∃ c ∈ t, ∀ q, c ≠ VTy.complN q
  | [], hu, _ => by simp [unwrapSlot] at hu
  | .complN p :: r, hu, _ => by
      simp only [unwrapSlot, Option.map_eq_none_iff] at hu
      obtain ⟨c, hc, hcc⟩ := unwrapSlot_none_mem r hu (by
        intro hc2
        rw [hc2] at hu
        simp [unwrapSlot] at hu)
      exact ⟨c, by simp [hc], hcc⟩
  | .complT :: r, _, _ => ⟨.complT, by simp, by intro q hq; exact VTy.noConfusion hq⟩
  | .anyValue c :: r, _, _ => ⟨.anyValue c, by simp, by intro q hq; exact VTy.noConfusion hq⟩
  | .isValue v :: r, _, _ => ⟨.isValue v, by simp, by intro q hq; exact VTy.noConfusion hq⟩
  | .desc fs :: r, _, _ => ⟨.desc fs, by simp, by intro q hq; exact VTy.noConfusion hq⟩
  | .notPresent :: r, _, _ => ⟨.notPresent, by simp, by intro q hq; exact VTy.noConfusion hq⟩

/-- payloadsOf agrees with a successful unwrapSlot. -/
theorem payloadsOf_eq_unwrap : ∀ (t ps : Ty), unwrapSlot t = some ps →
    payloadsOf t = ps
  | [], ps, hu => by
      simp only [unwrapSlot, Option.some.injEq] at hu
      subst hu
      rfl
  | .complN p :: r, ps, hu => by
      simp only [unwrapSlot] at hu
      cases hr : unwrapSlot r with
      | none => rw [hr] at hu; simp at hu
      | some rs =>
          rw [hr, Option.map_some, Option.some.injEq] at hu
          subst hu
          show payloadsOf (VTy.complN p :: r) = p :: rs
          have := payloadsOf_eq_unwrap r rs hr
          unfold payloadsOf at this ⊢
          simp only [List.flatMap_cons]
          rw [this]
          simp
  | .complT :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .anyValue c :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .isValue v :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .desc fs :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction
  | .notPresent :: r, ps, hu => by simp only [unwrapSlot] at hu; contradiction

/-- Unwrapping preserves coverage (payloads through the complN
    recursion). -/
theorem unwrapSlot_ty_cov {η : HeapCallableTy} {t' t : Ty}
    (h : tyCov η t' t) {ps : Ty}
    (hu : unwrapSlot t = some ps) :
    ∃ ps', unwrapSlot t' = some ps' ∧ tyCov η ps' ps := by
  obtain ⟨c1, c2⟩ := unwrapSlot_char t ps hu
  cases ht' : unwrapSlot t' with
  | none =>
      cases t' with
      | nil => exact absurd ht' (by simp [unwrapSlot])
      | cons a r =>
          exfalso
          obtain ⟨c, hcm, hcc⟩ := unwrapSlot_none_mem (a :: r) ht' (by simp)
          obtain ⟨b, hb, hac⟩ := h c hcm
          obtain ⟨q, hq, -⟩ := c2 b hb
          rw [hq] at hac
          have h1 := atomCov_tmoves hac
          cases c with
          | complN p => exact absurd rfl (hcc p)
          | complT | anyValue _ | isValue _ | desc _ | notPresent =>
              simp [tmovesV] at h1
  | some ps' =>
      refine ⟨ps', rfl, ?_⟩
      obtain ⟨c1', -⟩ := unwrapSlot_char t' ps' ht'
      intro x hx
      have hxmem : VTy.complN x ∈ t' := c1' x hx
      obtain ⟨b, hb, hac⟩ := h _ hxmem
      obtain ⟨q, hq, hqmem⟩ := c2 b hb
      rw [hq] at hac
      have hq' : q ∈ ps := by
        obtain ⟨q2, hq2, hq2m⟩ := c2 (VTy.complN q) (hq ▸ hb)
        cases hq2
        exact hq2m
      exact ⟨q, hq', atomCov_pay hac⟩

theorem popAObj_cons_eq {t : Ty} {σ σ2 : List Ty}
    (hp : popAObj (t :: σ) = some σ2) : σ2 = σ := by
  unfold popAObj popA at hp
  cases h1 : popTy [.anyValue (.obj Bool.true)] (t :: σ) with
  | some σ0 =>
      rw [h1] at hp
      have h2 : (some σ0 : Option _) = some σ2 := hp
      injection h2 with h2
      have h0 : σ0 = σ := popTy_cons_some_eq h1
      exact h2.symm.trans h0
  | none =>
      rw [h1] at hp
      have h2 : popTy [.anyValue (.obj Bool.false)] (t :: σ) = some σ2 := hp
      exact popTy_cons_some_eq h2

/-- Object pops are covariant: a refined stack below a successful
    object pop also pops, to the same tail. -/
theorem popAObj_cov {t' t : Ty} {σ' σ : List Ty}
    (hslot : slotLe t' t) (hrest : stackLe σ' σ)
    (hp : popAObj (t :: σ) = some σ) : popAObj (t' :: σ') = some σ' := by
  have main : ∀ (b : Bool),
      popTy [.anyValue (.obj b)] (t :: σ) = some σ →
      popTy [.anyValue (.obj b)] (t' :: σ') = some σ' :=
    fun _ hb => popTy_cov hslot hrest hb
  unfold popAObj popA at hp ⊢
  cases h1 : popTy [.anyValue (.obj Bool.true)] (t :: σ) with
  | some σ0 =>
      rw [h1] at hp
      have h2 : (some σ0 : Option _) = some σ := hp
      injection h2 with h2
      have h0 : σ0 = σ := popTy_cons_some_eq h1
      rw [h0] at h1
      rw [main Bool.true h1]
      rfl
  | none =>
      rw [h1] at hp
      have h2 : popTy [.anyValue (.obj Bool.false)] (t :: σ) = some σ := hp
      cases h1' : popTy [.anyValue (.obj Bool.true)] (t' :: σ') with
      | some r => exact congrArg some (popTy_cons_some_eq h1')
      | none =>
          rw [main Bool.false h2]
          rfl

theorem popTyN_cov (n : Nat) : ∀ (T : Ty) {σ' σ σ0 : List Ty},
    stackLe σ' σ → popTyN n T σ = some σ0 →
    ∃ σ0', popTyN n T σ' = some σ0' ∧ stackLe σ0' σ0 := by
  induction n with
  | zero =>
      intro T σ' σ σ0 h hp
      simp only [popTyN] at hp
      cases hp
      exact ⟨σ', rfl, h⟩
  | succ m ih =>
      intro T σ' σ σ0 h hp
      cases σ with
      | nil =>
          cases σ' with
          | nil =>
              simp only [popTyN, popTy] at hp
              simp at hp
          | cons a' r' => exact absurd h (by simp [stackLe])
      | cons a r =>
          cases σ' with
          | nil => exact absurd h (by simp [stackLe])
          | cons a' r' =>
              obtain ⟨hslot, hrest⟩ := h
              cases hpop : tmoves a T with
              | false =>
                  simp only [popTyN, popTy, hpop, reduceIte] at hp
                  simp at hp
              | true =>
                  have haT : tmoves a' T = Bool.true := tmoves_trans hslot.1 hpop
                  simp only [popTyN, popTy, hpop, reduceIte] at hp
                  simp only [popTyN, popTy, haT, reduceIte] at ⊢
                  obtain ⟨σ0', hp', hle'⟩ := ih T hrest hp
                  exact ⟨σ0', hp', hle'⟩

theorem stackLe_slotsLe : ∀ {σ' σ : List Ty}, stackLe σ' σ →
    slotsLe σ' σ
  | [], [], _ => True.intro
  | a' :: σ', a :: σ, h => by
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1, stackLe_slotsLe h2⟩

theorem stackLe_length : ∀ {σ' σ : List Ty}, stackLe σ' σ →
    σ'.length = σ.length
  | [], [], _ => rfl
  | a' :: σ', a :: σ, h => by
      obtain ⟨-, hrest⟩ := h
      rw [List.length_cons, List.length_cons, stackLe_length hrest]

theorem stackLe_append : ∀ {a' a b' b : List Ty},
    stackLe a' a → stackLe b' b → stackLe (a' ++ b') (a ++ b)
  | [], [], b', b, _, hb => hb
  | a1 :: ar, b1 :: br, b', b, ha, hb => ⟨ha.1, stackLe_append ha.2 hb⟩
  | [], _ :: _, _, _, h, _ => absurd h (by simp [stackLe])
  | _ :: _, [], _, _, h, _ => absurd h (by simp [stackLe])

theorem stackLe_reverse : ∀ {σ' σ : List Ty}, stackLe σ' σ →
    stackLe σ'.reverse σ.reverse
  | [], [], _ => True.intro
  | a' :: σ', a :: σ, h => by
      obtain ⟨h1, h2⟩ := h
      rw [List.reverse_cons, List.reverse_cons]
      exact stackLe_append (stackLe_reverse h2) ⟨h1, True.intro⟩

theorem popArgs_cov {ps : List Ty} {σ' σ : List Ty}
    (h : stackLe σ' σ) (hp : popArgs ps σ = Bool.true) :
    popArgs ps σ' = Bool.true := by
  simp only [popArgs] at hp ⊢
  rw [Bool.and_eq_true] at hp
  obtain ⟨hlen, hle⟩ := hp
  have hge : σ.length ≥ ps.length := of_decide_eq_true hlen
  have hlen' : σ'.length = σ.length := stackLe_length h
  refine (Bool.and_eq_true _ _) |>.mpr ⟨?_, ?_⟩
  · simp only [decide_eq_true_eq, ge_iff_le]
    omega
  · exact leTy_cov
        (stackLe_slotsLe (stackLe_reverse (stackLe_take ps.length h))) hle

theorem bareSlot_pure : ∀ (t wt : Ty), bareSlot t = some wt →
    ∀ a ∈ t, isBareVTy a = Bool.true := by
  intro t
  induction t with
  | nil => intro wt hb a ha; cases ha
  | cons b rest ih =>
      intro wt hb a ha
      simp only [bareSlot] at hb
      cases hib : isBareVTy b with
      | false => rw [hib] at hb; simp at hb
      | true =>
          rw [hib] at hb
          cases hrest : bareSlot rest with
          | none => rw [hrest] at hb; simp at hb
          | some rs =>
              rw [hrest] at hb
              simp only [Option.map_some, Option.some.injEq] at hb
              subst hb
              match List.mem_cons.mp ha with
              | Or.inl he => rw [he]; exact hib
              | Or.inr hr => exact ih rs hrest a hr

theorem bareSlot_eq_self : ∀ (t : Ty), (∀ a ∈ t, isBareVTy a = Bool.true) →
    bareSlot t = some t
  | [], _ => rfl
  | a :: rest, hp => by
      have hrest : ∀ x ∈ rest, isBareVTy x = Bool.true :=
        fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [bareSlot, hp a (List.mem_cons_self ..),
        bareSlot_eq_self rest hrest]
      rfl

theorem bareSlot_cov {t' t : Ty} (h : slotLe t' t) {wt : Ty}
    (hb : bareSlot t = some wt) :
    bareSlot t' = some t' ∧ slotLe (t'.map VTy.complN) (wt.map VTy.complN) := by
  have hpure := bareSlot_pure t wt hb
  have hpure' : ∀ a' ∈ t', isBareVTy a' = Bool.true := by
    intro a' ha'
    obtain ⟨a, ha, haa⟩ := tyLe_cov_atoms h.1 a' ha'
    exact isBareVTy_of_cover (hpure a ha) haa
  have hwt : wt = t := by
    have hs := bareSlot_eq_self t hpure
    rw [hs] at hb
    simp only [Option.some.injEq] at hb
    exact hb.symm
  subst hwt
  exact ⟨bareSlot_eq_self t' hpure', complN_map_cov h⟩

theorem unwrapSlot_pure : ∀ (t ps : Ty), unwrapSlot t = some ps →
    ∀ a ∈ t, ∃ p, a = .complN p := by
  intro t
  induction t with
  | nil => intro ps hu a ha; cases ha
  | cons b rest ih =>
      intro ps hu a ha
      cases b with
      | complN p =>
          rw [show unwrapSlot (VTy.complN p :: rest) =
            Option.map (fun ps => p :: ps) (unwrapSlot rest) from rfl] at hu
          cases hrest : unwrapSlot rest with
          | none =>
              rw [hrest] at hu
              have hnone : none = some ps := hu
              cases hnone
          | some rs =>
              rw [hrest] at hu
              simp only [Option.map_some, Option.some.injEq] at hu
              match List.mem_cons.mp ha with
              | Or.inl he => exact ⟨p, he⟩
              | Or.inr hr => exact ih rs hrest a hr
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [unwrapSlot] at hu
          simp at hu

theorem unwrapSlot_eq {t ps : Ty} (hu : unwrapSlot t = some ps) :
    ps = payloadsOf t := by
  induction t generalizing ps with
  | nil =>
      simp only [unwrapSlot, payloadsOf] at hu ⊢
      simp only [Option.some.injEq] at hu
      exact hu.symm
  | cons b rest ih =>
      cases b with
      | complN p =>
          rw [show unwrapSlot (VTy.complN p :: rest) =
            Option.map (fun ps => p :: ps) (unwrapSlot rest) from rfl] at hu
          cases hrest : unwrapSlot rest with
          | none =>
              rw [hrest] at hu
              have hnone : none = some ps := hu
              cases hnone
          | some rs =>
              rw [hrest] at hu
              simp only [Option.map_some, Option.some.injEq] at hu
              subst hu
              simp only [payloadsOf, List.flatMap_cons]
              congr 1
              exact ih hrest
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [unwrapSlot] at hu
          simp at hu

theorem unwrapSlot_eq_self : ∀ (t : Ty), (∀ a ∈ t, ∃ p, a = .complN p) →
    unwrapSlot t = some (payloadsOf t)
  | [], _ => rfl
  | a :: rest, hp => by
      cases a with
      | complN p =>
          have hrest := unwrapSlot_eq_self rest
            (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          rw [show unwrapSlot (VTy.complN p :: rest) =
            Option.map (fun ps => p :: ps) (unwrapSlot rest) from rfl, hrest]
          simp [payloadsOf]
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          obtain ⟨q, hq⟩ := hp _ (List.mem_cons_self ..)
          exact VTy.noConfusion hq

theorem unwrapSlot_cov {t' t : Ty} (h : slotLe t' t) {ps : Ty}
    (hu : unwrapSlot t = some ps) :
    unwrapSlot t' = some (payloadsOf t') ∧ slotLe (payloadsOf t') ps := by
  have hpure := unwrapSlot_pure t ps hu
  have hps : ps = payloadsOf t := unwrapSlot_eq hu
  subst hps
  have hpure' : ∀ a' ∈ t', ∃ p, a' = .complN p := by
    intro a' ha'
    obtain ⟨a, ha, haa⟩ := tyLe_cov_atoms h.1 a' ha'
    obtain ⟨q, hq⟩ := hpure a ha
    rw [hq] at haa
    cases a' with
    | complN p' => exact ⟨p', rfl⟩
    | complT | anyValue _ | isValue _ | desc _ | notPresent =>
        simp [tmovesV] at haa
  have heq' : unwrapSlot t' = some (payloadsOf t') :=
    unwrapSlot_eq_self t' hpure'
  refine ⟨heq', ?_, ?_⟩
  · unfold tyLe tmoves
    simp only [List.all_eq_true, List.any_eq_true]
    exact payloadsOf_cov (tyLe_cov_atoms h.1)
  · intro hpsne
    have hne : t ≠ [] := by
      intro hc
      subst hc
      simp only [payloadsOf, List.flatMap_nil] at hpsne
      exact hpsne rfl
    have hne' : t' ≠ [] := h.2 hne
    exact payloadsOf_ne hne' hpure'

/- ## Proof layer XI: meet/remove/completion-kind covariance (the
    split sites' lattice behavior). The atom-cover (∀∃) interface:
    refined split outputs are covered by coarse split outputs. -/

theorem tyLe_of_atom_cov {t' t : Ty}
    (h : ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true) : tyLe t' t := by
  unfold tyLe tmoves
  simp only [List.all_eq_true, List.any_eq_true]
  exact h

/-- The three stubborn meetAtom combos, as standalone lemmas in
    ORIGINAL form (for exact-wiring into the grid). -/

theorem meetAtom_le_left : ∀ a b m, meetAtom a b = some m →
    tmovesV m a = Bool.true := by
  intro a b m h
  cases b with
  | complN q | complT =>
      simp only [meetAtom] at h
      exact absurd h (by simp)
  | notPresent | anyValue c2 | isValue w | desc fs2 =>
      cases a <;>
        simp only [meetAtom, tmovesV, beq_iff_eq, decide_eq_true_eq,
          Option.some.injEq] at h ⊢ <;>
        (try split at h) <;>
        simp_all [tmovesV_refl, tagOf] <;>
        first
        | rfl
        | (next htag => subst h; exact decide_eq_true htag)
        | (subst h; simp [tmovesV])
        | (subst h; exact tmovesV_refl _)

theorem meetTy_le_left (S T : Ty) : tyLe (meetTy S T) S := by
  unfold tyLe tmoves meetTy
  simp only [List.all_eq_true]
  intro m hm
  simp only [List.mem_flatMap] at hm
  obtain ⟨a, ha, ⟨b, hb, hm⟩⟩ := hm
  cases hma : meetAtom a b with
  | none => simp [hma] at hm
  | some m' =>
      simp only [hma, List.mem_singleton] at hm
      subst hm
      apply List.any_eq_true.mpr
      exact ⟨a, ha, meetAtom_le_left a b _ hma⟩

theorem removeAtom_le_left : ∀ a T a', a' ∈ removeAtom a T →
    tmovesV a' a = Bool.true := by
  intro a T a' h
  simp only [removeAtom] at h
  by_cases hd : T.any (fun b => tmovesV a b) = Bool.true
  · rw [if_pos hd] at h; cases h
  · rw [if_neg hd] at h
    cases a with
    | anyValue c =>
        cases c with
        | bool =>
            simp only [isBoolClass] at h
            repeat' split at h
            all_goals simp_all [isBoolSing, tmovesV] <;>
              first | rfl | simp [tagOf] | exact tmovesV_refl _
        | undef | null | num | str | obj b | list | desc =>
            simp only [isBoolClass] at h
            simp at h
            subst h
            exact tmovesV_refl _
    | complN p | complT | isValue v | desc fs | notPresent =>
        simp only [isBoolClass] at h
        simp at h
        subst h
        exact tmovesV_refl _

theorem removeTy_le_left (S T : Ty) : tyLe (removeTy S T) S := by
  unfold tyLe tmoves removeTy
  simp only [List.all_eq_true]
  intro a' ha'
  simp only [List.mem_flatMap] at ha'
  obtain ⟨a, ha, hmem⟩ := ha'
  apply List.any_eq_true.mpr
  exact ⟨a, ha, removeAtom_le_left a T a' hmem⟩

theorem meetAtom_cov_aad {c1 c2 : Ctor} {fs : List Field} {m' : VTy}
    (hcov : tmovesV (VTy.desc fs) (VTy.anyValue c1) = Bool.true)
    (hm' : meetAtom (VTy.desc fs) (VTy.anyValue c2) = some m') :
    ∃ m, meetAtom (VTy.anyValue c1) (VTy.anyValue c2) = some m
      ∧ tmovesV m' m = Bool.true := by
  cases c1 with
  | desc =>
      cases c2 with
      | desc =>
          simp only [meetAtom, Option.some.injEq] at hm'
          subst hm'
          exact ⟨.anyValue Ctor.desc, rfl, by simp [tmovesV]⟩
      | undef | null | bool | num | str | obj _ | list =>
          exact absurd hm' (by simp [meetAtom])
  | undef | null | bool | num | str | obj _ | list =>
      exact absurd hcov (by simp [tmovesV])

theorem meetAtom_cov_aai {c1 c2 : Ctor} {v : JSValue} {m' : VTy}
    (hcov : tmovesV (VTy.isValue v) (VTy.anyValue c1) = Bool.true)
    (hm' : meetAtom (VTy.isValue v) (VTy.anyValue c2) = some m') :
    ∃ m, meetAtom (VTy.anyValue c1) (VTy.anyValue c2) = some m
      ∧ tmovesV m' m = Bool.true := by
  simp only [meetAtom, tmovesV] at hm' hcov ⊢
  split at hm'
  · next hcond =>
      have h1 : tagOf v = c1 := of_decide_eq_true hcov
      simp only [Option.some.injEq] at hm'
      subst hm'
      refine ⟨VTy.anyValue c1, ?_, ?_⟩
      · rw [if_pos (show c1 = c2 from h1.symm.trans hcond)]
      · exact decide_eq_true h1
  · exact absurd hm' (by simp)

theorem meetAtom_cov_dad {fs2 : List Field} {c : Ctor} {fs : List Field} {m' : VTy}
    (hcov : tmovesV (VTy.desc fs) (VTy.anyValue c) = Bool.true)
    (hm' : meetAtom (VTy.desc fs) (VTy.desc fs2) = some m') :
    ∃ m, meetAtom (VTy.anyValue c) (VTy.desc fs2) = some m
      ∧ tmovesV m' m = Bool.true := by
  simp only [meetAtom, tmovesV] at hm' hcov ⊢
  split at hm'
  · next hcond =>
      simp only [Option.some.injEq] at hm'
      subst hm'
      cases c <;> simp_all [meetAtom, tmovesV, tmovesV_refl]
  · exact absurd hm' (by simp)

theorem meetAtom_cov_iii {v v' w : JSValue} {m' : VTy}
    (hcov : tmovesV (VTy.isValue v') (VTy.isValue v) = Bool.true)
    (hm' : meetAtom (VTy.isValue v') (VTy.isValue w) = some m') :
    ∃ m, meetAtom (VTy.isValue v) (VTy.isValue w) = some m
      ∧ tmovesV m' m = Bool.true := by
  simp only [meetAtom, tmovesV, beq_iff_eq, decide_eq_true_eq,
    Option.some.injEq] at hm' hcov ⊢
  split at hm'
  · next hcond =>
      simp only [Option.some.injEq] at hm'
      subst hm'
      refine ⟨VTy.isValue v, ?_, ?_⟩
      · rw [if_pos (show (v == w) = Bool.true by
          rw [← hcov]
          exact hcond)]
      · simp [tmovesV, hcov]
  · exact absurd hm' (by simp)

theorem meetAtom_cov_iai {c : Ctor} {v w : JSValue} {m' : VTy}
    (hcov : tmovesV (VTy.isValue v) (VTy.anyValue c) = Bool.true)
    (hm' : meetAtom (VTy.isValue v) (VTy.isValue w) = some m') :
    ∃ m, meetAtom (VTy.anyValue c) (VTy.isValue w) = some m
      ∧ tmovesV m' m = Bool.true := by
  simp only [meetAtom, tmovesV] at hm' hcov ⊢
  split at hm'
  · next hcond =>
      have h1 : tagOf v = c := of_decide_eq_true hcov
      have h2 : v = w := by simpa [beq_iff_eq] using hcond
      simp only [Option.some.injEq] at hm'
      subst hm'
      refine ⟨VTy.isValue w, ?_, ?_⟩
      · rw [if_pos (show (tagOf w = c) from h2 ▸ h1)]
      · rw [h2]
        exact tmovesV_refl _
  · exact absurd hm' (by simp)

set_option maxHeartbeats 4000000 in
theorem meetAtom_cov {a' a b : VTy} (hcov : tmovesV a' a = Bool.true) {m' : VTy}
    (hm' : meetAtom a' b = some m') :
    ∃ m, meetAtom a b = some m ∧ tmovesV m' m = Bool.true := by
  cases b with
  | complN q | complT =>
      simp only [meetAtom] at hm'
      exact absurd hm' (by simp)
  | notPresent =>
      cases a <;> cases a' <;>
        first
        | (simp only [meetAtom, tmovesV, beq_iff_eq, decide_eq_true_eq,
            Option.some.injEq] at hm' hcov ⊢
           simp_all [tmovesV_refl])
  | anyValue c2 =>
      cases a <;> cases a' <;>
        first
        | exact meetAtom_cov_aai hcov hm'
        | exact meetAtom_cov_aad hcov hm'
        | (simp only [meetAtom, tmovesV, beq_iff_eq, decide_eq_true_eq,
            Option.some.injEq] at hm' hcov ⊢
           simp_all [tmovesV_refl])
  | isValue w =>
      cases a <;> cases a' <;>
        first
        | exact meetAtom_cov_iii hcov hm'
        | exact meetAtom_cov_iai hcov hm'
        | (simp only [meetAtom, tmovesV, beq_iff_eq, decide_eq_true_eq,
            Option.some.injEq] at hm' hcov ⊢
           simp_all [tmovesV_refl])
  | desc fs2 =>
      cases a <;> cases a' <;>
        first
        | exact meetAtom_cov_dad hcov hm'
        | (simp only [meetAtom, tmovesV, beq_iff_eq, decide_eq_true_eq,
            Option.some.injEq] at hm' hcov ⊢
           simp_all [tmovesV_refl])

theorem meetTy_cov {S' S T : Ty}
    (hcov : ∀ a' ∈ S', ∃ a ∈ S, tmovesV a' a = Bool.true) :
    ∀ m' ∈ meetTy S' T, ∃ m ∈ meetTy S T, tmovesV m' m = Bool.true := by
  intro m' hm'
  simp only [meetTy, List.mem_flatMap] at hm' ⊢
  obtain ⟨a', ha', b, hb, hmem⟩ := hm'
  cases hmeet : meetAtom a' b with
  | none =>
      exfalso
      rw [hmeet] at hmem
      cases hmem
  | some w =>
      rw [hmeet] at hmem
      have hwm : m' = w := by simpa using hmem
      subst hwm
      obtain ⟨a, ha, haa⟩ := hcov _ ha'
      obtain ⟨m, hm, hcover⟩ := meetAtom_cov haa hmeet
      refine ⟨m, ⟨a, ha, ⟨b, hb, ?_⟩⟩, hcover⟩
      rw [hm]
      exact List.mem_singleton.mpr rfl

/- ## Proof layer XII preamble: slot purity.

    kTest covariance needs the coarse slot to be pure-completion:
    every push in the checker is pure (complTy/completionOf push
    pure-completion slots; all other pushes are pure-bare), and
    purity is inherited downward under slotLe. -/

def slotCompl (t : Ty) : Prop :=
  ∀ a ∈ t, (∃ p, a = .complN p) ∨ a = .complT

theorem slotCompl_of_cover {t' t : Ty} (h : slotLe t' t)
    (ht : slotCompl t) : slotCompl t' := by
  intro a' ha'
  obtain ⟨a, ha, haa⟩ := tyLe_cov_atoms h.1 a' ha'
  obtain ⟨p, hp⟩ | ht2 := ht a ha
  · cases a' with
    | complN p' => exact Or.inl ⟨p', rfl⟩
    | complT => simp [tmovesV, hp] at haa
    | anyValue _ | isValue _ | desc _ | notPresent => simp [tmovesV, hp] at haa
  · cases a' with
    | complT => exact Or.inr rfl
    | complN p => exact Or.inl ⟨p, rfl⟩
    | anyValue _ | isValue _ | desc _ | notPresent => simp [tmovesV, ht2] at haa

theorem complTy_compl : ∀ (cs : List Pending), slotCompl (complTy cs)
  | [] => by
      intro a ha
      simp only [complTy, List.filterMap_nil, List.flatten_nil,
        List.append_nil, complCanThrow, List.any_nil, Bool.or_false,
        if_false] at ha
      cases ha
  | c :: rest => by
      intro a ha
      have ih := complTy_compl rest
      cases c with
      | normal t =>
          simp only [complTy, List.filterMap_cons, List.flatten_cons] at ha
          rcases List.mem_append.mp ha with h1 | h2
          · rcases List.mem_append.mp h1 with h3 | h4
            · simp only [List.mem_map] at h3
              obtain ⟨p, -, hpa⟩ := h3
              exact Or.inl ⟨p, hpa.symm⟩
            · exact ih a (List.mem_append.mpr (Or.inl h4))
          · exact ih a (List.mem_append.mpr (Or.inr h2))
      | throw =>
          simp only [complTy, List.filterMap_cons, List.flatten_cons,
            complCanThrow, List.any_cons, Bool.true_or, if_true] at ha
          rcases List.mem_append.mp ha with h1 | h2
          · exact ih a (List.mem_append.mpr (Or.inl h1))
          · simp only [List.mem_singleton] at h2
            exact Or.inr h2

theorem complOnly_of_compl {t : Ty} (ht : slotCompl t) :
    complOnly t = Bool.true := by
  induction t with
  | nil => rfl
  | cons a rest ih =>
      simp only [complOnly, Bool.and_eq_true]
      refine ⟨?_, ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))⟩
      obtain ⟨p, hp⟩ | ht2 := ht a (List.mem_cons_self ..)
      · subst hp; rfl
      · subst ht2; rfl

theorem complOnly_compl {t : Ty} (h : complOnly t = Bool.true) :
    slotCompl t := by
  induction t with
  | nil => intro a ha; cases ha
  | cons a rest ih =>
      intro b hb
      simp only [complOnly, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases a with
      | complN p =>
          rcases List.mem_cons.mp hb with he | hr
          · rw [he]; exact Or.inl ⟨p, rfl⟩
          · exact ih h2 b hr
      | complT =>
          rcases List.mem_cons.mp hb with he | hr
          · rw [he]; exact Or.inr rfl
          · exact ih h2 b hr
      | anyValue _ | isValue _ | desc _ | notPresent => simp at h1

theorem slotCompl_side {t : Ty} (ht : slotCompl t) (hne : t ≠ []) :
    complNormals t ≠ [] ∨ complHasThrow t = Bool.true := by
  cases t with
  | nil => exact absurd rfl hne
  | cons a rest =>
      obtain ⟨p, hp⟩ | ht2 := ht a (List.mem_cons_self ..)
      · subst hp
        exact Or.inl (fun hc => absurd hc (by simp [complNormals]))
      · subst ht2
        exact Or.inr (by
          simp only [complHasThrow, List.any_cons, Bool.true_or])

/-- removeAtom is covariant: any atom surviving the refined atom's
    removal is covered by an atom surviving the coarse atom's
    removal. -/
theorem removeAtom_cov {a' a : VTy} (haa : tmovesV a' a = Bool.true)
    (T : Ty) : ∀ x' ∈ removeAtom a' T,
    ∃ x ∈ removeAtom a T, tmovesV x' x = Bool.true := by
  intro x' hx'
  cases hf' : T.any (fun c => tmovesV a' c) with
  | true =>
      simp only [removeAtom, hf', reduceIte] at hx'
      cases hx'
  | false =>
      have hbf : T.any (fun c => tmovesV a c) = Bool.false := by
        cases hbf : T.any (fun c => tmovesV a c) with
        | true =>
            exfalso
            obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hbf
            rw [List.any_eq_true.mpr ⟨c, hc1, tmovesV_trans haa hc2⟩]
              at hf'
            exact Bool.noConfusion hf'
        | false => rfl
      cases hb'eq : isBoolClass a' with
      | true =>
          -- a' IS the bool class; only the class covers it
          have ha'cl : a' = .anyValue .bool := isBoolClass_inv hb'eq
          rw [ha'cl] at haa hx'
          have hbl : a = .anyValue .bool := boolClass_cover haa
          rw [hbl]
          exact ⟨x', hx', tmovesV_refl _⟩
      | false =>
          simp only [removeAtom, hf', hb'eq] at hx'
          simp at hx'
          obtain rfl : x' = a' := hx'
          cases hbeq : isBoolClass a with
          | false =>
              refine ⟨a, ?_, haa⟩
              simp only [removeAtom, hbf, hbeq] at ⊢
              simp
          | true =>
              -- a = the bool class; a' is one of its singletons
              have hbl : a = .anyValue .bool := isBoolClass_inv hbeq
              rw [hbl] at haa hbf ⊢
              rcases covers_boolClass haa with rfl | rfl | rfl
              · exact absurd hb'eq (by simp [isBoolClass])
              · -- a' = the TRUE singleton; its presence in T would
                -- have filtered a' (hf'), so the puncture keeps it
                by_cases hc : T.any (isBoolSing Bool.true) = Bool.true
                · exfalso
                  rw [List.any_eq_true.mpr ⟨_, T_has_sing T Bool.true hc,
                    tmovesV_refl _⟩] at hf'
                  exact Bool.noConfusion hf'
                · -- puncture of the class: hasFalse → [TRUE-sing],
                  -- else the class itself; both cover TRUE-sing
                  by_cases h2 : T.any (isBoolSing Bool.false) = Bool.true
                  · refine ⟨VTy.isValue (.boolean Bool.true), ?_,
                      tmovesV_refl _⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.1
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_neg hc,
                      if_pos h2]
                    exact List.mem_singleton.mpr rfl
                  · refine ⟨.anyValue .bool, ?_, haa⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.1
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_neg hc,
                      if_neg h2]
                    exact List.mem_singleton.mpr rfl
              · -- a' = the FALSE singleton; symmetric
                by_cases hc : T.any (isBoolSing Bool.false) = Bool.true
                · exfalso
                  rw [List.any_eq_true.mpr ⟨_, T_has_sing T Bool.false hc,
                    tmovesV_refl _⟩] at hf'
                  exact Bool.noConfusion hf'
                · by_cases h1 : T.any (isBoolSing Bool.true) = Bool.true
                  · refine ⟨VTy.isValue (.boolean Bool.false), ?_,
                      tmovesV_refl _⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.2
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_pos h1]
                    exact List.mem_singleton.mpr rfl
                  · refine ⟨.anyValue .bool, ?_, haa⟩
                    have hc2 : ¬((T.any (isBoolSing Bool.true)
                        && T.any (isBoolSing Bool.false))
                        = Bool.true) := by
                      intro hcc
                      rw [Bool.and_eq_true] at hcc
                      exact hc hcc.2
                    simp only [removeAtom]
                    rw [if_neg (by rw [hbf]; exact fun h => Bool.noConfusion h),
                      if_pos isBoolClass_reduce, if_neg hc2, if_neg h1,
                      if_neg hc]
                    exact List.mem_singleton.mpr rfl

theorem removeTy_cov {t' t T : Ty}
    (hcov : ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true) :
    ∀ x' ∈ removeTy t' T, ∃ x ∈ removeTy t T, tmovesV x' x = Bool.true := by
  intro x' hx'
  simp only [removeTy, List.mem_flatMap] at hx'
  obtain ⟨a', ha', hxm⟩ := hx'
  obtain ⟨a, ha, haa⟩ := hcov a' ha'
  obtain ⟨x, hx, hxx⟩ := removeAtom_cov haa T x' hxm
  exact ⟨x, List.mem_flatMap.mpr ⟨a, ha, hx⟩, hxx⟩

theorem complNormals_cov {t' t : Ty}
    (hcov : ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true) :
    ∀ x' ∈ complNormals t', ∃ x ∈ complNormals t, tmovesV x' x = Bool.true := by
  intro x' hx'
  simp only [complNormals, List.mem_filterMap] at hx'
  obtain ⟨a', ha', hmem⟩ := hx'
  cases a' with
  | complN p =>
      have hxe : x' = .complN p := by
        have h0 : (some (VTy.complN p) : Option VTy) = some x' := hmem
        have h1 : VTy.complN p = x' := by simpa using h0
        exact h1.symm
      subst hxe
      obtain ⟨a, ha, haa⟩ := hcov _ ha'
      obtain ⟨q, hq⟩ := tmovesV_complN_inv haa
      subst hq
      exact ⟨.complN q, by
        simp only [complNormals, List.mem_filterMap]
        exact ⟨.complN q, ha, rfl⟩, haa⟩
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      exfalso
      have h0 : (none : Option VTy) = some x' := hmem
      cases h0

theorem complHasThrow_cov {t' t : Ty}
    (hcov : ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true) :
    complHasThrow t' = Bool.true → complHasThrow t = Bool.true := by
  intro h
  obtain ⟨a', ha', hab⟩ := List.any_eq_true.mp h
  obtain ⟨a, ha, haa⟩ := hcov a' ha'
  cases a' with
  | complT =>
      cases a with
      | complT =>
          exact List.any_eq_true.mpr ⟨.complT, ha, rfl⟩
      | complN p | anyValue _ | isValue _ | desc _ | notPresent =>
          simp [tmovesV] at haa
  | complN p | anyValue _ | isValue _ | desc _ | notPresent =>
      exfalso
      simp at hab

/- ## Proof layer II: the abstraction commutes with machine pushes -/

/-- frameOk at above = none is exactly frameChecks. -/
theorem frameOk_none_elim {sigs : SigTable} {η : HeapCallableTy} {f : Fr}
    (h : frameOk sigs η none f) : frameChecks sigs η f := by
  obtain ⟨-, hchk⟩ := h
  exact hchk

theorem frameOk_none_intro {sigs : SigTable} {η : HeapCallableTy} {f : Fr}
    (h : frameChecks sigs η f) : frameOk sigs η none f :=
  ⟨Or.inl rfl, h⟩

/- ## Proof layer II: the abstraction commutes with machine pushes -/

theorem mapM_singleton {α β : Type} {f : α → Option β} (a : α) :
    List.mapM f [a] = (f a).map (fun b => [b]) := by
  simp only [List.mapM, List.mapM.loop]
  cases f a <;> rfl

theorem markThrow_const (sigs : SigTable) (v : JSValue) (res : TCResult) :
    markThrow sigs (.const v) res = res := by
  cases res with
  | flows fb =>
      simp only [markThrow, exprCanThrow]
      cases v <;> simp [exprCanThrow]
  | reject site why => rfl

theorem checkSeq_kEval_const {sigs : SigTable} {r : Ty} {W : World} {v : JSValue}
    {rest : List Instr}
    (hok : ∀ vs, v = JSValue.listV vs →
      (vs.all (fun w => tmoves [typeOfV w] anyT)) = Bool.true) :
    checkSeq sigs r W (.kEval (.const v) :: rest)
      = checkSeq sigs r
          { W with σ := [normalizeAtom W.η (typeOfV v)] :: W.σ } rest := by
  cases v with
  | listV vs =>
      have hball := hok vs rfl
      have h1 : typeOfE sigs W.Γ (Expr.const (JSValue.listV vs))
          = some [VTy.isValue (JSValue.listV vs)] := by
        rw [typeOfE, if_pos hball]; rfl
      simp only [checkSeq, h1, List.map, normalizeAtom, normalizeTy, typeOfV,
        markThrow_const, List.cons_append, List.nil_append]
  | undefined | null | boolean _ | number _ | str _ | obj _ | descV _
  | compl _ _ =>
      simp only [checkSeq, typeOfE, typeOfV, List.map, normalizeAtom,
        normalizeTy, markThrow_const, List.cons_append, List.nil_append]

/-- kEval of a nat literal: push the singleton number. -/
theorem checkSeq_kEval_nat {sigs : SigTable} {r : Ty} {W : World} {n : Nat}
    {rest : List Instr} :
    checkSeq sigs r W (.kEval (.nat n) :: rest)
      = checkSeq sigs r
          { W with σ := [normalizeAtom W.η (VTy.isValue (.number (↑n : Int)))] :: W.σ } rest := by
  simp only [checkSeq, typeOfE, normalizeTy, List.map]
  cases checkSeq sigs r
      { W with σ := [normalizeAtom W.η (VTy.isValue (.number (↑n : Int)))] :: W.σ } rest with
  | flows fb => simp only [markThrow, exprCanThrow, Bool.or_false]
  | reject site why => rfl

/-- kEval of a bound variable: push the looked-up (canonical) type. -/
theorem checkSeq_kEval_nv {sigs : SigTable} {r : Ty} {W : World} {x : «String»}
    {v : JSValue} {rest : List Instr}
    (hΓ : tyLookup W.Γ x = some [normalizeAtom W.η (typeOfV v)]) :
    checkSeq sigs r W (.kEval (.nv x) :: rest)
      = checkSeq sigs r
          { W with σ := [normalizeAtom W.η (typeOfV v)] :: W.σ } rest := by
  simp only [checkSeq, typeOfE, hΓ, normalizeTy, List.map,
    normalizeAtom_idem]
  cases checkSeq sigs r
      { W with σ := [normalizeAtom W.η (typeOfV v)] :: W.σ } rest with
  | flows fb => simp only [markThrow, exprCanThrow, Bool.or_false]
  | reject site why => rfl

/-- kPop: drop the top slot (the machine fells on an empty stack -
    those states are ill-typed and never reach this lemma). -/
theorem mergeTC_noFlows (res : TCResult) : mergeTC noFlows res = res := by
  cases res with
  | flows f => rfl
  | reject site why => rfl

theorem forkTC_cons (site : Instr) (u : World) (k : World → TCResult) :
    forkTC site [u] k = k u := by
  simp only [forkTC, List.foldl, mergeTC_noFlows, forkTC_cons]

theorem checkSeq_kPop {sigs : SigTable} {r : Ty} {W : World} {ts : Ty} {σ' : List Ty}
    {rest : List Instr} (hσ : W.σ = ts :: σ') :
    checkSeq sigs r W (.kPop :: rest)
      = checkSeq sigs r { W with σ := σ' } rest := by
  simp only [checkSeq, step1, hσ, List.foldl, mergeTC_noFlows, forkTC_cons]

/-- kSet: bind the top slot into Γ (a completion-typed binding is
    fine — first-class completions). -/
theorem checkSeq_kSet {sigs : SigTable} {r : Ty} {W : World} {x : «String»}
    {ts : Ty} {σ' : List Ty} {rest : List Instr}
    (hσ : W.σ = ts :: σ') :
    checkSeq sigs r W (.kSet x :: rest)
      = checkSeq sigs r { W with Γ := (x, ts) :: W.Γ, σ := σ'} rest := by
  simp only [checkSeq, step1, hσ, List.foldl, mergeTC_noFlows, forkTC_cons]

/- ## Proof layer V: the exact-match sr arms (head frame, above = none) -/

theorem lookup_mem {x : «String»} {v : JSValue} {env : Env}
    (h : lookup env x = some v) : (x, v) ∈ env := by
  induction env with
  | nil => simp [lookup] at h
  | cons hd tl ih =>
      obtain ⟨n, w⟩ := hd
      by_cases hx : n == x
      · simp only [lookup, hx, if_true, Option.some.injEq] at h
        rw [← h, beq_iff_eq.mp hx]
        exact List.Mem.head _
      · simp [lookup, hx] at h
        exact List.Mem.tail _ (ih h)

theorem checkSeq_reject_kPop {sigs : SigTable} {r : Ty} {W : World}
    {rest : List Instr} (hbad : step1 sigs .kPop W = none) :
    ∃ why, checkSeq sigs r W (.kPop :: rest)
      = TCResult.reject .kPop why := by
  simp only [checkSeq, hbad]
  exact ⟨_, rfl⟩

theorem checkSeq_reject_kWrapC {sigs : SigTable} {r : Ty} {W : World}
    {rest : List Instr} (hbad : step1 sigs (.kPrim1 .pWrapC) W = none) :
    ∃ why, checkSeq sigs r W (.kPrim1 .pWrapC :: rest)
      = TCResult.reject (.kPrim1 .pWrapC) why := by
  simp only [checkSeq, hbad]
  exact ⟨_, rfl⟩

theorem checkSeq_reject_kSet {sigs : SigTable} {r : Ty} {W : World} {x : «String»}
    {rest : List Instr} (hbad : step1 sigs (.kSet x) W = none) :
    ∃ why, checkSeq sigs r W (.kSet x :: rest)
      = TCResult.reject (.kSet x) why := by
  simp only [checkSeq, hbad]
  exact ⟨_, rfl⟩

/- Result accessors (reject-projectable). -/
def exitsT : TCResult → Bool
  | .flows f => f.exits
  | .reject _ _ => Bool.false

def throwsT : TCResult → Bool
  | .flows f => f.throws
  | .reject _ _ => Bool.false

def fallsT : TCResult → Worlds
  | .flows f => f.falls
  | .reject _ _ => []

def assumesT : TCResult → List «String»
  | .flows f => f.assumes
  | .reject _ _ => []

def divergesT : TCResult → Bool
  | .flows f => f.diverges
  | .reject _ _ => Bool.false

theorem fold_reject_absorb {α : Type} (J : α → TCResult) (s : Instr) (w : «String») :
    ∀ (as : List α),
      as.foldl (fun x a => mergeTC x (J a)) (TCResult.reject s w) = TCResult.reject s w := by
  intro as
  induction as with
  | nil => rfl
  | cons b bs ihb =>
      have h : (b :: bs).foldl (fun x a => mergeTC x (J a)) (TCResult.reject s w)
          = bs.foldl (fun x a => mergeTC x (J a)) (mergeTC (TCResult.reject s w) (J b)) := rfl
      rw [h]
      exact ihb

/-- Full characterization of the mergeTC fold: it rejects iff a
    component rejects; otherwise the record merges componentwise. -/
theorem fold_merge_flows {α : Type} (J : α → TCResult) :
    ∀ (ts : List α) (acc : TCResult),
      (∀ s w, ts.foldl (fun x a => mergeTC x (J a)) acc ≠ TCResult.reject s w) →
      (∀ a ∈ ts, ∃ fb, J a = TCResult.flows fb)
        ∧ ts.foldl (fun x a => mergeTC x (J a)) acc
            = TCResult.flows
                { exits := exitsT acc || ts.any (fun a => exitsT (J a)),
                  throws := throwsT acc || ts.any (fun a => throwsT (J a)),
                  falls := fallsT acc ++ ts.flatMap (fun a => fallsT (J a)),
                  diverges := divergesT acc || ts.any (fun a => divergesT (J a)),
                  assumes := assumesT acc ++ ts.flatMap (fun a => assumesT (J a)) } := by
  intro ts
  induction ts with
  | nil =>
      intro acc hnr
      refine ⟨?_, ?_⟩
      · intro a ha; cases ha
      · cases acc with
        | flows fb₀ =>
            cases fb₀
            simp [List.any_nil, List.flatMap_nil, exitsT, throwsT, fallsT,
              assumesT, divergesT]
        | reject s w => exact absurd rfl (hnr s w)
  | cons a as ih =>
      intro acc hnr
      have hstep : (a :: as).foldl (fun x a => mergeTC x (J a)) acc
          = as.foldl (fun x a => mergeTC x (J a)) (mergeTC acc (J a)) := rfl
      rw [hstep] at hnr ⊢
      cases acc with
      | reject s w =>
          have hseed : mergeTC (TCResult.reject s w) (J a) = TCResult.reject s w := rfl
          rw [hseed, fold_reject_absorb J s w as] at hnr
          exact absurd rfl (hnr s w)
      | flows fb₀ =>
          cases hJa : J a with
          | reject s w =>
              have hseed : mergeTC (TCResult.flows fb₀) (TCResult.reject s w)
                  = TCResult.reject s w := rfl
              rw [hJa, hseed, fold_reject_absorb J s w as] at hnr
              exact absurd rfl (hnr s w)
          | flows fba =>
              rw [hJa] at hnr
              obtain ⟨hmem, heq⟩ := ih _ hnr
              refine ⟨?_, ?_⟩
              · intro a' ha'
                cases List.mem_cons.mp ha' with
                | inl h => subst h; exact ⟨_, hJa⟩
                | inr h => exact hmem a' h
              · rw [heq]
                simp only [mergeTC, exitsT, throwsT, fallsT, assumesT,
                  divergesT, hJa, List.any_cons, List.flatMap_cons]
                simp [Bool.or_assoc, List.append_assoc]

/-- A flows result never equals a reject. -/
theorem ne_reject_of_flows {res : TCResult} {fb : Flows}
    (h : res = TCResult.flows fb) : ∀ s w, res ≠ TCResult.reject s w := by
  intro s w hsw
  rw [hsw] at h
  exact TCResult.noConfusion h

/-- THE NO-SILENT-FALLS INVARIANT: every checkSeq result that is
    flows with empty falls EXITED. The load-bearing structural fact
    of the checker — type_safety's frame demand (terminal) is
    of the checker — type_safety's frame demand (terminal) is
    transferable across instruction boundaries only because of it. -/
theorem complNormals_empty_cov {t' t : Ty}
    (hcov : ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true)
    (hnorm : complNormals t = []) : complNormals t' = [] := by
  cases hc : complNormals t' with
  | nil => rfl
  | cons x' xs =>
      exfalso
      obtain ⟨x, hx, -⟩ := complNormals_cov hcov x' (by rw [hc]; exact List.mem_cons_self ..)
      rw [hnorm] at hx
      cases hx

theorem complAtom_not_covered_bare {a' a : VTy}
    (h : tmovesV a' a = Bool.true) (hba : isBareVTy a = Bool.true) :
    isBareVTy a' = Bool.true := isBareVTy_of_cover hba h

theorem complOnly_cons_elim {a : VTy} {rest : Ty}
    (h : complOnly (a :: rest) = Bool.true) :
    (∃ p, a = .complN p) ∨ a = .complT := by
  simp only [complOnly, Bool.and_eq_true] at h
  cases a with
  | complN p => exact Or.inl ⟨p, rfl⟩
  | complT => exact Or.inr rfl
  | anyValue _ | isValue _ | desc _ | notPresent =>
      exact absurd h.1 (by simp)

theorem isBareVTy_of_bareSlot_mem : ∀ (t : Ty) (wt : Ty), bareSlot t = some wt →
    ∀ (a : VTy), a ∈ t → isBareVTy a = Bool.true
  | [], _, _, a, ha => by cases ha
  | b :: rest, wt, hb, a, ha => by
      cases hib : isBareVTy b with
      | true =>
          match List.mem_cons.mp ha with
          | Or.inl he => rw [he]; exact hib
          | Or.inr hr =>
              simp only [bareSlot, hib, Bool.and_eq_true] at hb
              cases hbs : bareSlot rest with
              | none => rw [hbs] at hb; simp at hb
              | some rs => exact isBareVTy_of_bareSlot_mem rest rs hbs a hr
      | false =>
          simp only [bareSlot, hib] at hb
          exact absurd hb (by simp)

theorem tmovesV_complN_bare_false : ∀ (a p : VTy), isBareVTy a = Bool.true →
    tmovesV (.complN p) a = Bool.false
  | .complN q, _, h => by
      simp only [isBareVTy, Bool.false_eq_true] at h
  | .complT, _, _ => rfl
  | .anyValue _, _, _ => rfl
  | .isValue _, _, _ => rfl
  | .desc _, _, _ => rfl
  | .notPresent, _, _ => rfl

/-- bareSlot preserves coverage (through the complN wrap). -/
theorem bareSlot_tyCov {η : HeapCallableTy} {t' t : Ty}
    (hcov : tyCov η t' t) {wt : Ty} (hb : bareSlot t = some wt) :
    bareSlot t' = some t' ∧ tyCov η (t'.map VTy.complN) (wt.map VTy.complN) := by
  have hpure := bareSlot_pure t wt hb
  have hwt : wt = t := by
    have hs := bareSlot_eq_self (t := t) hpure
    rw [hs] at hb
    simp only [Option.some.injEq] at hb
    exact hb.symm
  subst hwt
  have hpure' : ∀ a' ∈ t', isBareVTy a' = Bool.true := by
    intro a' ha'
    obtain ⟨a, ha, hac⟩ := hcov a' ha'
    exact isBareVTy_of_cover (hpure a ha) (atomCov_tmoves hac)
  refine ⟨bareSlot_eq_self t' hpure', ?_⟩
  intro b hbm
  simp only [List.mem_map] at hbm
  obtain ⟨a', ha', rfl⟩ := hbm
  obtain ⟨a, ha, hac⟩ := hcov a' ha'
  exact ⟨.complN a, by simp [ha], atomCov_complN_of hac⟩

theorem normalizeTy_slotLe {η : HeapCallableTy} {t' t : Ty}
    (hslot : slotLe t' t) (hcov : tyCov η t' t) :
    slotLe (normalizeTy η t') (normalizeTy η t) := by
  refine ⟨tyLe_of_atom_cov (fun a' ha' => ?_), ?_⟩
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp ha'
    obtain ⟨a, ha, hac⟩ := hcov b' hb'
    exact ⟨normalizeAtom η a, List.mem_map.mpr ⟨a, ha, rfl⟩,
      atomCov_tmoves (normalizeAtom_cov hac)⟩
  · intro hne
    have ht : t ≠ [] := by
      intro hte; rw [hte] at hne; simp [normalizeTy] at hne
    have ht' := hslot.2 ht
    cases t' with
    | nil => exact absurd rfl ht'
    | cons a r => simp [normalizeTy]

theorem step1_cov (sigs : SigTable) (i : Instr) :
    ∀ (w' w : World), worldLe w' w → ∀ ws, step1 sigs i w = some ws →
      ∃ ws', step1 sigs i w' = some ws' ∧
        ∀ u' ∈ ws', ∃ u ∈ ws, worldLe u' u := by
  intro w' w hwl ws hstep
  obtain ⟨η', Γ', σ'⟩ := w'
  obtain ⟨η, Γ, σ⟩ := w
  obtain ⟨hη, hΓ, hσ, hcovΓ, hcovσ⟩ := hwl
  cases i with
  | kEval e | kIte t e | kRet | kAssert | kTestVar x p
  | kRepeatWhile c b | kRepeatTest c b | kForStart x b | kForBody x l b =>
      simp only [step1, Option.some.injEq] at hstep
      subst hstep
      refine ⟨(⟨η', Γ', σ'⟩ : World) :: [], rfl, ?_⟩
      intro u' hu'
      simp only [List.mem_singleton] at hu'
      subst hu'
      exact ⟨⟨η, Γ, σ⟩, List.mem_singleton.mpr rfl, hη, hΓ, hσ, hcovΓ, hcovσ⟩
  | kPop =>
      cases σ with
      | nil => exact absurd hstep (by simp [step1])
      | cons t σr =>
          cases σ' with
          | nil => exact absurd hσ (by simp [stackLe])
          | cons t' σr' =>
              simp only [step1, Option.some.injEq] at hstep
              subst hstep
              refine ⟨(⟨η', Γ', σr'⟩ : World) :: [], rfl, ?_⟩
              intro u' hu'
              simp only [List.mem_singleton] at hu'
              subst hu'
              exact ⟨⟨η, Γ, σr⟩, List.mem_singleton.mpr rfl, hη, hΓ, hσ.2, hcovΓ, hcovσ.2⟩
  | kSet x =>
      cases σ with
      | nil => exact absurd hstep (by simp [step1])
      | cons t σr =>
          cases σ' with
          | nil => exact absurd hσ (by simp [stackLe])
          | cons t' σr' =>
              obtain ⟨hslot, hrest⟩ := hσ
              simp only [step1, Option.some.injEq] at hstep
              subst hstep
              refine ⟨(⟨η', (x, t') :: Γ', σr'⟩ : World) :: [], rfl, ?_⟩
              intro u' hu'
              simp only [List.mem_singleton] at hu'
              subst hu'
              exact ⟨⟨η, (x, t) :: Γ, σr⟩, List.mem_singleton.mpr rfl,
                hη, envLe_cons hΓ hslot, hrest,
                envCov_cons hcovΓ hcovσ.1, hcovσ.2⟩
  | kMkList n =>
      simp only [step1] at hstep
      cases hpop : popTyN n anyT σ with
      | none => simp only [hpop] at hstep; exact absurd hstep (by simp)
      | some mid =>
          simp only [hpop, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨mid', hpop', hle'⟩ := popTyN_cov n anyT hσ hpop
          obtain ⟨mid2, hpop2, hle2⟩ := popTyN_ty_cov n anyT hcovσ hpop
          have hmid : mid' = mid2 :=
            Option.some.inj (hpop'.symm.trans hpop2)
          subst hmid
          refine ⟨(⟨η', Γ', [.anyValue .list] :: mid'⟩ : World) :: [], ?_, ?_⟩
          · simp only [step1, hpop']
          · intro u' hu2
            simp only [List.mem_singleton] at hu2
            subst hu2
            exact ⟨⟨η, Γ, [.anyValue .list] :: mid⟩, List.mem_singleton.mpr rfl,
              hη, hΓ, ⟨slotLe_refl _, hle'⟩, hcovΓ,
              stackCov_cons_intro (tyCov_refl _ _) hle2⟩
  | kNewSlot sn =>
      simp only [step1] at hstep
      cases hsn : slotOfName sn with
      | none => simp only [hsn] at hstep; exact absurd hstep (by simp)
      | some sl =>
          simp only [hsn] at hstep
          cases σ with
          | nil => exact absurd hstep (by simp [popTy])
          | cons t σr =>
              cases σ' with
              | nil => exact absurd hσ (by simp [stackLe])
              | cons t' σr' =>
                  obtain ⟨hslot, hrest⟩ := hσ
                  cases hpop : popTy anyT (t :: σr) with
                  | none => simp only [hpop] at hstep; exact absurd hstep (by simp)
                  | some mid =>
                      have hmid : mid = σr := by
                        simp only [popTy] at hpop
                        cases hif : tmoves t anyT with
                        | false => rw [hif] at hpop; simp at hpop
                        | true =>
                            rw [hif] at hpop
                            simp only [Option.some.injEq, reduceIte] at hpop
                            exact hpop.symm
                      subst hmid
                      have hpop' : popTy anyT (t' :: σr') = some σr' :=
                        popTy_cov hslot hrest hpop
                      simp only [hpop, Option.some.injEq] at hstep
                      subst hstep
                      refine ⟨(⟨η', Γ', objT :: σr'⟩ : World) :: [], ?_, ?_⟩
                      · simp only [step1, hsn, hpop']
                      · intro u' hu2
                        simp only [List.mem_singleton] at hu2
                        subst hu2
                        exact ⟨⟨η, Γ, objT :: mid⟩,
                          List.mem_singleton.mpr rfl, hη, hΓ,
                          ⟨slotLe_refl _, hrest⟩, hcovΓ,
                          stackCov_cons_intro (tyCov_refl _ _) hcovσ.2⟩
  | kUnwrap =>
      cases σ with
      | nil => exact absurd hstep (by simp [step1])
      | cons t σr =>
          cases σ' with
          | nil => exact absurd hσ (by simp [stackLe])
          | cons t' σr' =>
              obtain ⟨hslot, hrest⟩ := hσ
              simp only [step1] at hstep
              cases hu : unwrapSlot t with
              | none => simp only [hu] at hstep; exact absurd hstep (by simp)
              | some ps =>
                  simp only [hu, Option.map_some, Option.some.injEq] at hstep
                  subst hstep
                  obtain ⟨hu', hslot2⟩ := unwrapSlot_cov hslot hu
                  simp only [step1, hu', Option.map_some]
                  obtain ⟨ps2, hps2, hps2c⟩ := unwrapSlot_ty_cov hcovσ.1 hu
                  have hpe : payloadsOf t' = ps2 := payloadsOf_eq_unwrap t' ps2 hps2
                  rw [hpe] at hslot2 ⊢
                  refine ⟨(⟨η', Γ', ps2 :: σr'⟩ : World) :: [], rfl, ?_⟩
                  intro u' hu2
                  simp only [List.mem_singleton] at hu2
                  subst hu2
                  exact ⟨⟨η, Γ, ps :: σr⟩, List.mem_singleton.mpr rfl, hη, hΓ,
                    ⟨hslot2, hrest⟩, hcovΓ,
                    stackCov_cons_intro hps2c hcovσ.2⟩
  | kPrim1 p =>
      cases hpt : primTys p with
      | none =>
          cases p with
          | pWrapC =>
              cases σ with
              | nil => exact absurd hstep (by simp [step1])
              | cons t σr =>
                  cases σ' with
                  | nil => exact absurd hσ (by simp [stackLe])
                  | cons t' σr' =>
                      obtain ⟨hslot, hrest⟩ := hσ
                      simp only [step1] at hstep
                      cases hco : complOnly t with
                      | true =>
                          -- coarse: identity push of t. The refined
                          -- slot inherits completion-purity, so the
                          -- refined branch is identity too.
                          have hco' : complOnly t' = Bool.true :=
                            complOnly_of_compl
                              (slotCompl_of_cover hslot (complOnly_compl hco))
                          simp only [hco, hco', reduceIte,
                            Option.some.injEq] at hstep
                          subst hstep
                          simp only [step1, hco', reduceIte]
                          refine ⟨(⟨η', Γ', t' :: σr'⟩ : World) :: [], rfl, ?_⟩
                          intro u' hu2
                          simp only [List.mem_singleton] at hu2
                          subst hu2
                          exact ⟨⟨η, Γ, t :: σr⟩, List.mem_singleton.mpr rfl,
                            hη, hΓ, ⟨hslot, hrest⟩, hcovΓ, hcovσ⟩
                      | false =>
                          -- coarse NOT compl-pure but accepted: the
                          -- bareSlot branch fired, so t is pure-bare.
                          -- A completion atom of t' would need a
                          -- completion cover in t - impossible - so
                          -- t' is pure-bare (false) or empty (true).
                          simp only [hco, reduceIte] at hstep
                          cases hb : bareSlot t with
                          | none => simp only [hb] at hstep
                                    exact absurd hstep (by simp)
                          | some wt =>
                              simp only [hb, Option.map_some,
                                Option.some.injEq] at hstep
                              obtain ⟨hb', hslot2⟩ := bareSlot_cov hslot hb
                              cases hc2 : complOnly t' with
                              | true =>
                                  cases t' with
                                  | nil =>
                                      cases hstep
                                      simp only [step1, hc2, reduceIte]
                                      refine ⟨(⟨η', Γ', ([] : Ty) :: σr'⟩ : World) :: [], rfl, ?_⟩
                                      intro u' hu2
                                      simp only [List.mem_singleton] at hu2
                                      subst hu2
                                      exact ⟨⟨η, Γ, wt.map VTy.complN :: σr⟩,
                                         List.mem_singleton.mpr rfl, hη, hΓ,
                                         ⟨hslot2, hrest⟩, hcovΓ,
                                         stackCov_cons_intro tyCov_nil hcovσ.2⟩
                                   | cons a' rest' =>
                                      exfalso
                                      -- hc2: every atom of t' compl; a
                                      -- completion atom can never be
                                      -- covered by t's pure-bare atoms
                                      cases hcp : a' with
                                      | complN p =>
                                          obtain ⟨a, ha, haa⟩ :=
                                            tyLe_cov_atoms hslot.1
                                              (.complN p)
                                              (by rw [hcp]; exact List.mem_cons_self ..)
                                          have hbar : isBareVTy a = Bool.true :=
                                            isBareVTy_of_bareSlot_mem t wt hb a ha
                                          rw [tmovesV_complN_bare_false a p
                                            hbar] at haa
                                          exact Bool.noConfusion haa
                                      | complT =>
                                          obtain ⟨a, ha, haa⟩ :=
                                            tyLe_cov_atoms hslot.1 .complT
                                              (by rw [hcp]; exact List.mem_cons_self ..)
                                          have hbar : isBareVTy a = Bool.true :=
                                            isBareVTy_of_bareSlot_mem t wt hb a ha
                                          cases a with
                                          | complT =>
                                              simp [isBareVTy] at hbar
                                          | complN q | anyValue _
                                          | isValue _ | desc _ | notPresent =>
                                              simp [tmovesV] at haa
                                      | anyValue _ | isValue _ | desc _
                                      | notPresent =>
                                          have := complOnly_cons_elim hc2
                                          exact absurd this (by
                                            intro h
                                            rcases h with ⟨p, hp⟩ | hp
                                            · rw [hcp] at hp; simp at hp
                                            · rw [hcp] at hp; simp at hp)
                              | false =>
                                  cases hstep
                                  simp only [step1, hc2, reduceIte, hb',
                                    Option.map_some]
                                  refine ⟨(⟨η', Γ', t'.map VTy.complN :: σr'⟩ : World) :: [], rfl, ?_⟩
                                  intro u' hu2
                                  simp only [List.mem_singleton] at hu2
                                  subst hu2
                                  exact ⟨⟨η, Γ, wt.map VTy.complN :: σr⟩,
                                     List.mem_singleton.mpr rfl, hη, hΓ,
                                     ⟨hslot2, hrest⟩, hcovΓ,
                                     stackCov_cons_intro
                                       (bareSlot_tyCov hcovσ.1 hb).2 hcovσ.2⟩
           | pThrowC =>
              cases σ with
              | nil => exact absurd hstep (by simp [step1])
              | cons t σr =>
                  cases σ' with
                  | nil => exact absurd hσ (by simp [stackLe])
                  | cons t' σr' =>
                      obtain ⟨-, hrest⟩ := hσ
                      simp only [step1, Option.some.injEq] at hstep
                      subst hstep
                      refine ⟨(⟨η', Γ', [VTy.complT] :: σr'⟩ : World) :: [], rfl, ?_⟩
                      intro u' hu2
                      simp only [List.mem_singleton] at hu2
                      subst hu2
                      exact ⟨⟨η, Γ, [VTy.complT] :: σr⟩,
                         List.mem_singleton.mpr rfl, hη, hΓ,
                         ⟨slotLe_refl _, hrest⟩, hcovΓ,
                         stackCov_cons_intro (tyCov_refl _ _) hcovσ.2⟩
          | pIsObj | pIsNotObj | pIsNotU | pHasCall | pHasCtor | pIsU
          | pIsTrue | pIsFalse | pNullOrUnd | pIsNull
          | pIsType _ | pHasField _ | pIsStr _ | pDescField _
          | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion | pPred _ _ =>
              simp only [step1, hpt, Option.some.injEq] at hstep
              subst hstep
              refine ⟨(⟨η', Γ', σ'⟩ : World) :: [], by
                simp only [step1, hpt], ?_⟩
              intro u' hu2
              simp only [List.mem_singleton] at hu2
              subst hu2
              exact ⟨⟨η, Γ, σ⟩, List.mem_singleton.mpr rfl, hη, hΓ, hσ, hcovΓ, hcovσ⟩
      | some tt =>
          obtain ⟨tin, tout⟩ := tt
          cases p with
          | pWrapC | pThrowC => exact absurd hpt (by simp [primTys])
          | pIsObj | pIsNotObj | pIsNotU | pHasCall | pHasCtor | pIsU
          | pIsTrue | pIsFalse | pNullOrUnd | pIsNull
          | pIsType _ | pHasField _ | pIsStr _ | pDescField _
          | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion | pPred _ _ =>
          cases σ with
          | nil => simp only [step1, hpt] at hstep
                   exact absurd hstep (by simp [popTy])
          | cons t σr =>
              cases σ' with
              | nil => exact absurd hσ (by simp [stackLe])
              | cons t' σr' =>
                  obtain ⟨hslot, hrest⟩ := hσ
                  simp only [step1, hpt] at hstep
                  cases hpop : popTy tin (t :: σr) with
                  | none => simp only [hpop] at hstep
                            exact absurd hstep (by simp)
                  | some mid =>
                      have hmid : mid = σr := by
                        simp only [popTy] at hpop
                        cases hif : tmoves t tin with
                        | false => rw [hif] at hpop; simp at hpop
                        | true =>
                            rw [hif] at hpop
                            simp only [Option.some.injEq, reduceIte] at hpop
                            exact hpop.symm
                      subst hmid
                      have hpop' : popTy tin (t' :: σr') = some σr' :=
                        popTy_cov hslot hrest hpop
                      simp only [hpop, Option.some.injEq] at hstep
                      subst hstep
                      refine ⟨(⟨η', Γ', tout :: σr'⟩ : World) :: [], ?_, ?_⟩
                      · simp only [step1, hpt, hpop']
                      · intro u' hu2
                        simp only [List.mem_singleton] at hu2
                        subst hu2
                        exact ⟨⟨η, Γ, tout :: mid⟩,
                           List.mem_singleton.mpr rfl, hη, hΓ,
                           ⟨slotLe_refl _, hrest⟩, hcovΓ,
                           stackCov_cons_intro (tyCov_refl _ _) hcovσ.2⟩
  | kCall f n =>
      simp only [step1] at hstep
      cases hsig : sigFind sigs f with
      | none => simp only [hsig] at hstep; exact absurd hstep (by simp)
      | some s =>
          obtain ⟨ps, retj⟩ := s
          simp only [hsig] at hstep
          cases har : (ps.length == n) || (ps.length == n + 1) with
          | false => simp only [har] at hstep; exact absurd hstep (by simp)
          | true =>
              simp only [har] at hstep
              cases hpa : popArgs (if ps.length == n then ps else ps.take n) σ with
              | false => simp only [hpa] at hstep
                         exact absurd hstep (by simp)
              | true =>
                  simp only [hpa, Option.some.injEq] at hstep
                  subst hstep
                  have hpa' : popArgs (if ps.length == n then ps else ps.take n) σ'
                      = Bool.true := popArgs_cov hσ hpa
                  refine ⟨(⟨η', Γ', complTy retj :: σ'.drop n⟩ : World) :: [], ?_, ?_⟩
                  · simp only [step1, hsig, har, hpa']
                  · intro u' hu2
                    simp only [List.mem_singleton] at hu2
                    subst hu2
                    exact ⟨⟨η, Γ, complTy retj :: σ.drop n⟩,
                       List.mem_singleton.mpr rfl, hη, hΓ,
                       ⟨slotLe_refl _, stackLe_drop n hσ⟩, hcovΓ,
                       stackCov_cons_intro (tyCov_refl _ _)
                         (stackCov_drop n hcovσ)⟩
  | kIMeth nm n =>
      simp only [step1] at hstep
      cases har : mopArity nm == some n with
      | false => simp only [har] at hstep; exact absurd hstep (by simp)
      | true =>
          simp only [har] at hstep
          cases hpop : popTyN n anyT σ with
          | none => simp only [hpop] at hstep
                    exact absurd hstep (by simp)
          | some mid =>
              simp only [hpop] at hstep
              cases mid with
              | nil => exact absurd hstep (by simp [popAObj, popA, popTy])
              | cons m mr =>
                  cases hpop2 : popAObj (m :: mr) with
                  | none => simp only [hpop2] at hstep
                            exact absurd hstep (by simp)
                  | some m2 =>
                      have hm2 : m2 = mr := popAObj_cons_eq hpop2
                      subst hm2
                      simp only [hpop2, Option.some.injEq] at hstep
                      subst hstep
                      obtain ⟨mid', hpop', hle'⟩ := popTyN_cov n anyT hσ hpop
                      obtain ⟨midc, hpopc, hcovc⟩ := popTyN_ty_cov n anyT hcovσ hpop
                      cases mid' with
                      | nil => exact absurd hle' (by simp [stackLe])
                      | cons m' mr' =>
                          have hmc : midc = m' :: mr' :=
                            (Option.some.inj (hpop'.symm.trans hpopc)).symm
                          rw [hmc] at hcovc
                          obtain ⟨hslotm, hrestm⟩ := hle'
                          have hpa' : popAObj (m' :: mr')
                              = some mr' := popAObj_cov hslotm hrestm hpop2
                          refine ⟨(⟨η', Γ', complTy (mopResult nm) :: mr'⟩ : World) :: [], ?_, ?_⟩
                          · simp only [step1, har, hpop']
                            rw [hpa']
                          · intro u' hu2
                            simp only [List.mem_singleton] at hu2
                            subst hu2
                            exact ⟨⟨η, Γ, complTy (mopResult nm) :: m2⟩,
                              List.mem_singleton.mpr rfl, hη, hΓ,
                              ⟨slotLe_refl _, hrestm⟩, hcovΓ,
                              stackCov_cons_intro (tyCov_refl _ _) hcovc.2⟩
  | kTest =>
      cases σ with
      | nil => exact absurd hstep (by simp [step1])
      | cons t σr =>
          cases σ' with
          | nil => exact absurd hσ (by simp [stackLe])
          | cons t' σr' =>
              obtain ⟨hslot, hrest⟩ := hσ
              simp only [step1] at hstep
              cases hco : complOnly t with
              | false => simp only [hco, reduceIte] at hstep
                         exact absurd hstep (by simp)
              | true =>
                  simp only [hco, reduceIte] at hstep
                  have hpure : slotCompl t := complOnly_compl hco
                  have hpure' : slotCompl t' := slotCompl_of_cover hslot hpure
                  have hcov : ∀ a' ∈ t', ∃ a ∈ t, tmovesV a' a = Bool.true :=
                    tyLe_cov_atoms hslot.1
                  have hne : t ≠ [] := by
                    intro hc
                    subst hc
                    simp only [complNormals, List.filterMap_nil,
                      complHasThrow, List.any_nil, Bool.or_false,
                      List.nil_append, reduceIte] at hstep
                    exact absurd hstep (by simp)
                  have hne' : t' ≠ [] := hslot.2 hne
                  cases hnorm : complNormals t with
                  | nil =>
                      have hnorm' : complNormals t' = [] :=
                        complNormals_empty_cov hcov hnorm
                      cases hthrow : complHasThrow t with
                      | false =>
                          simp only [hnorm, hthrow, List.append_nil,
                            reduceIte] at hstep
                          exact absurd hstep (by simp)
                      | true =>
                          simp only [hnorm, hthrow, List.nil_append, reduceIte,
                            Option.some.injEq] at hstep
                          subst hstep
                          cases hthrow' : complHasThrow t' with
                          | false =>
                              rcases slotCompl_side hpure' hne' with H | H
                              · rw [hnorm'] at H; exact absurd rfl H
                              · rw [hthrow'] at H; exact Bool.noConfusion H
                          | true =>
                              have hco' : complOnly t' = Bool.true :=
                                complOnly_of_compl hpure'
                              simp only [step1, hco', hnorm', hthrow', reduceIte,
                                List.nil_append]
                              refine ⟨(⟨η', Γ', [.isValue (.boolean Bool.true)]
                                :: [VTy.complT] :: σr'⟩ : World) :: [], rfl, ?_⟩
                              intro u' hu2
                              simp only [List.mem_singleton] at hu2
                              subst hu2
                              exact ⟨⟨η, Γ, [.isValue (.boolean Bool.true)]
                                 :: [VTy.complT] :: σr⟩,
                                 List.mem_singleton.mpr rfl, hη, hΓ,
                                 ⟨slotLe_refl _, ⟨slotLe_refl _, hrest⟩⟩, hcovΓ,
                                 stackCov_cons_intro (tyCov_refl _ _)
                                   (stackCov_cons_intro (tyCov_refl _ _) hcovσ.2)⟩
                   | cons n1 ns =>
                      cases hthrow : complHasThrow t with
                      | false =>
                          simp only [hnorm, hthrow, List.append_nil, reduceIte,
                            Option.some.injEq] at hstep
                          subst hstep
                          have hnorm'ne : complNormals t' ≠ [] := by
                            rcases slotCompl_side hpure' hne' with H | H
                            · exact H
                            · exact absurd (complHasThrow_cov hcov H)
                                (by rw [hthrow]; simp)
                          cases hnorm' : complNormals t' with
                          | nil => exact absurd hnorm' hnorm'ne
                          | cons h1 hs =>
                              have hco' : complOnly t' = Bool.true :=
                                complOnly_of_compl hpure'
                              cases hthrow' : complHasThrow t' with
                              | false =>
                                  simp only [step1, hco', hnorm', hthrow', reduceIte,
                                    List.append_nil]
                                  refine ⟨(⟨η', Γ', [.isValue (.boolean Bool.false)]
                                    :: (h1 :: hs) :: σr'⟩ : World) :: [], rfl, ?_⟩
                                  intro u' hu2
                                  simp only [List.mem_singleton] at hu2
                                  subst hu2
                                  have hle : tyLe (h1 :: hs) (n1 :: ns) := by
                                    have hle2 := tyLe_of_atom_cov
                                      (complNormals_cov hcov)
                                    rw [hnorm', hnorm] at hle2
                                    exact hle2
                                  have hcn : tyCov η' (h1 :: hs) (n1 :: ns) := by
                                    rw [← hnorm', ← hnorm]
                                    exact tyCov_complNormals hcovσ.1
                                  exact ⟨⟨η, Γ, [.isValue (.boolean Bool.false)]
                                    :: (n1 :: ns) :: σr⟩,
                                    List.mem_singleton.mpr rfl, hη, hΓ,
                                    ⟨slotLe_refl _, ⟨⟨hle, by
                                      intro _ hc2
                                      exact List.cons_ne_nil h1 hs hc2⟩, hrest⟩⟩,
                                    hcovΓ,
                                    stackCov_cons_intro (tyCov_refl _ _)
                                      (stackCov_cons_intro hcn hcovσ.2)⟩
                              | true =>
                                  exact absurd (complHasThrow_cov hcov hthrow')
                                    (by rw [hthrow]; simp)
                      | true =>
                          simp only [hnorm, hthrow, List.cons_append,
                            List.nil_append, reduceIte,
                            Option.some.injEq] at hstep
                          subst hstep
                          cases hnorm' : complNormals t' with
                          | nil =>
                              have hthrow' : complHasThrow t' = Bool.true := by
                                rcases slotCompl_side hpure' hne' with H | H
                                · rw [hnorm'] at H; exact absurd rfl H
                                · exact H
                              have hco' : complOnly t' = Bool.true :=
                                complOnly_of_compl hpure'
                              simp only [step1, hco', hnorm', hthrow', reduceIte,
                                List.cons_append, List.nil_append]
                              refine ⟨(⟨η', Γ', [.isValue (.boolean Bool.true)]
                                :: [VTy.complT] :: σr'⟩ : World) :: [], rfl, ?_⟩
                              intro u' hu2
                              simp only [List.mem_singleton] at hu2
                              subst hu2
                              exact ⟨⟨η, Γ, [.isValue (.boolean Bool.true)]
                                :: [VTy.complT] :: σr⟩,
                                 List.mem_cons.mpr (Or.inr
                                   (List.mem_singleton.mpr rfl)), hη, hΓ,
                                 ⟨slotLe_refl _, ⟨slotLe_refl _, hrest⟩⟩, hcovΓ,
                                 stackCov_cons_intro (tyCov_refl _ _)
                                   (stackCov_cons_intro (tyCov_refl _ _) hcovσ.2)⟩
                          | cons h1 hs =>
                              have hco' : complOnly t' = Bool.true :=
                                complOnly_of_compl hpure'
                              cases hthrow' : complHasThrow t' with
                              | false =>
                                  simp only [step1, hco', hnorm', hthrow',
                                    reduceIte, List.append_nil]
                                  refine ⟨(⟨η', Γ', [.isValue (.boolean Bool.false)]
                                    :: (h1 :: hs) :: σr'⟩ : World) :: [], rfl, ?_⟩
                                  intro u' hu2
                                  simp only [List.mem_singleton] at hu2
                                  subst hu2
                                  have hle : tyLe (h1 :: hs) (n1 :: ns) := by
                                    have hle2 := tyLe_of_atom_cov
                                      (complNormals_cov hcov)
                                    rw [hnorm', hnorm] at hle2
                                    exact hle2
                                  have hcn : tyCov η' (h1 :: hs) (n1 :: ns) := by
                                    rw [← hnorm', ← hnorm]
                                    exact tyCov_complNormals hcovσ.1
                                  exact ⟨⟨η, Γ, [.isValue (.boolean Bool.false)]
                                    :: (n1 :: ns) :: σr⟩,
                                    List.mem_cons.mpr (Or.inl rfl), hη, hΓ,
                                    ⟨slotLe_refl _, ⟨⟨hle, by
                                      intro _ hc2
                                      exact List.cons_ne_nil h1 hs hc2⟩, hrest⟩⟩,
                                    hcovΓ,
                                    stackCov_cons_intro (tyCov_refl _ _)
                                      (stackCov_cons_intro hcn hcovσ.2)⟩
                              | true =>
                                  simp only [step1, hco', hnorm', hthrow',
                                    reduceIte, List.cons_append, List.nil_append]
                                  have hle : tyLe (h1 :: hs) (n1 :: ns) := by
                                    have hle2 := tyLe_of_atom_cov
                                      (complNormals_cov hcov)
                                    rw [hnorm', hnorm] at hle2
                                    exact hle2
                                  have hcn : tyCov η' (h1 :: hs) (n1 :: ns) := by
                                    rw [← hnorm', ← hnorm]
                                    exact tyCov_complNormals hcovσ.1
                                  refine ⟨(⟨η', Γ', [.isValue (.boolean Bool.false)]
                                    :: (h1 :: hs) :: σr'⟩ : World)
                                    :: (⟨η', Γ', [.isValue (.boolean Bool.true)]
                                    :: [VTy.complT] :: σr'⟩ : World) :: [],
                                    ?_, ?_⟩
                                  · rfl
                                  · intro u' hu2
                                    simp only [List.mem_cons, List.mem_singleton] at hu2
                                    rcases hu2 with rfl | hu2
                                    · exact ⟨⟨η, Γ, [.isValue (.boolean Bool.false)]
                                        :: (n1 :: ns) :: σr⟩,
                                        List.mem_cons.mpr (Or.inl rfl), hη, hΓ,
                                        ⟨slotLe_refl _, ⟨⟨hle, by
                                          intro _ hc2
                                          exact List.cons_ne_nil h1 hs hc2⟩, hrest⟩⟩,
                                        hcovΓ,
                                        stackCov_cons_intro (tyCov_refl _ _)
                                          (stackCov_cons_intro hcn hcovσ.2)⟩
                                    · rcases hu2 with h2 | h2
                                      · subst h2
                                        exact ⟨⟨η, Γ, [.isValue (.boolean Bool.true)]
                                          :: [VTy.complT] :: σr⟩,
                                          List.mem_cons.mpr
                                            (Or.inr (List.mem_singleton.mpr rfl)),
                                          hη, hΓ, ⟨slotLe_refl _,
                                          ⟨slotLe_refl _, hrest⟩⟩, hcovΓ,
                                          stackCov_cons_intro (tyCov_refl _ _)
                                            (stackCov_cons_intro
                                              (tyCov_refl _ _) hcovσ.2)⟩
                                      · cases h2
/- ## Generic fold/exit helpers for the verdict- and element-folds. -/

/-- A fold from a flows seed with exits = true keeps exits = true
    (merges OR it; a rejection absorbs and contradicts flows). -/
theorem foldl_exits_true {α : Type} (J : α → TCResult) :
    ∀ (l : List α) (seed : TCResult) (fb : Flows),
      (∃ f0, seed = TCResult.flows f0 ∧ f0.exits = Bool.true) →
      l.foldl (fun acc a => mergeTC acc (J a)) seed = TCResult.flows fb →
        fb.exits = Bool.true := by
  intro l
  induction l with
  | nil =>
      intro seed fb hseed h
      obtain ⟨f0, hf0, hex⟩ := hseed
      rw [hf0] at h
      have hinj := TCResult.flows.inj h
      subst hinj
      exact hex
  | cons a as ih =>
      intro seed fb hseed h
      obtain ⟨f0, hf0, hex⟩ := hseed
      rw [hf0] at h
      have hstep : (a :: as).foldl (fun acc b => mergeTC acc (J b)) (TCResult.flows f0)
          = as.foldl (fun acc b => mergeTC acc (J b)) (mergeTC (TCResult.flows f0) (J a)) := rfl
      rw [hstep] at h
      cases hJ : J a with
      | reject s w =>
          rw [hJ] at h
          have hrej : mergeTC (TCResult.flows f0) (TCResult.reject s w)
              = TCResult.reject s w := rfl
          rw [hrej, fold_reject_absorb J s w as] at h
          exact TCResult.noConfusion h
      | flows fb2 =>
          rw [hJ] at h
          refine ih _ fb ⟨{ exits := f0.exits || fb2.exits,
                             throws := f0.throws || fb2.throws,
                             falls := f0.falls ++ fb2.falls,
                             diverges := f0.diverges || fb2.diverges,
                             assumes := f0.assumes ++ fb2.assumes }, rfl, ?_⟩ h
          show (f0.exits || fb2.exits) = Bool.true
          rw [hex]; simp

/-- A nonempty fold whose elements' empty-falls results exit: the
    final falls = [] forces every element's falls = [], so some
    element contributes exits = true. -/
theorem foldl_exits_gen {α : Type} (J : α → TCResult)
    (hJ : ∀ (a : α) (fb : Flows), J a = TCResult.flows fb →
      fb.falls = [] → fb.exits = Bool.true) :
    ∀ (l : List α) (seed : TCResult) (fb : Flows),
      (∃ f0, seed = TCResult.flows f0) → l ≠ [] →
      l.foldl (fun acc a => mergeTC acc (J a)) seed = TCResult.flows fb →
        fb.falls = [] → fb.exits = Bool.true := by
  intro l
  induction l with
  | nil => intro seed fb _ hne; exact absurd rfl hne
  | cons a as ih =>
      intro seed fb hseed _ h hf
      obtain ⟨f0, hf0⟩ := hseed
      rw [hf0] at h
      have hstep : (a :: as).foldl (fun acc b => mergeTC acc (J b)) (TCResult.flows f0)
          = as.foldl (fun acc b => mergeTC acc (J b)) (mergeTC (TCResult.flows f0) (J a)) := rfl
      rw [hstep] at h
      cases hJ' : J a with
      | reject s w =>
          rw [hJ'] at h
          have hrej : mergeTC (TCResult.flows f0) (TCResult.reject s w)
              = TCResult.reject s w := rfl
          rw [hrej, fold_reject_absorb J s w as] at h
          exact TCResult.noConfusion h
      | flows fb2 =>
          rw [hJ'] at h
          cases has : as with
          | nil =>
              rw [has, List.foldl_nil] at h
              have hinj := TCResult.flows.inj h
              subst hinj
              have hf2 : fb2.falls = [] := by
                cases hf0 : f0.falls with
                | nil => rw [hf0] at hf; exact hf
                | cons v vs => rw [hf0] at hf; simp at hf
              have hex2 := hJ a fb2 hJ' hf2
              show (f0.exits || fb2.exits) = Bool.true
              rw [hex2]; simp
          | cons b bs =>
              refine ih _ fb ⟨_, rfl⟩ (by rw [has]; exact List.cons_ne_nil _ _) h hf

theorem checkSeq_kTest_normal {sigs : SigTable} {r : Ty} {W : World} {p : VTy}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [VTy.complN p] :: σ') :
    checkSeq sigs r W (.kTest :: rest)
      = checkSeq sigs r { W with σ := [.isValue (.boolean Bool.false)] :: [VTy.complN p] :: σ' } rest := by
  simp only [checkSeq, step1, hσ, complOnly, complNormals, complHasThrow, List.filterMap_cons, List.filterMap_nil, List.any_cons, List.any_nil, Bool.true_or, List.isEmpty_cons, ite_true, if_true, Bool.false_or, Bool.true_and, List.cons_append, List.nil_append, forkTC, List.foldl, mergeTC_noFlows]

theorem checkSeq_kTest_throw {sigs : SigTable} {r : Ty} {W : World}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [VTy.complT] :: σ') :
    checkSeq sigs r W (.kTest :: rest)
      = checkSeq sigs r { W with σ := [.isValue (.boolean Bool.true)] :: [VTy.complT] :: σ' } rest := by
  simp only [checkSeq, step1, hσ, complOnly, complNormals, complHasThrow, List.filterMap_cons, List.filterMap_nil, List.any_cons, List.any_nil, Bool.true_or, List.isEmpty_cons, ite_true, if_true, Bool.false_or, Bool.true_and, List.cons_append, List.nil_append, forkTC, List.foldl, mergeTC_noFlows]

theorem checkSeq_kUnwrap {sigs : SigTable} {r : Ty} {W : World} {p : VTy}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [VTy.complN p] :: σ') :
    checkSeq sigs r W (.kUnwrap :: rest)
      = checkSeq sigs r { W with σ := [p] :: σ' } rest := by
  simp only [checkSeq, step1, hσ, unwrapSlot, Option.map_some, forkTC, List.foldl,
    mergeTC_noFlows]

theorem checkSeq_pWrapC {sigs : SigTable} {r : Ty} {W : World} {v : JSValue}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [typeOfV v] :: σ')
    (hbar : isBareVTy (typeOfV v) = Bool.true) :
    checkSeq sigs r W (.kPrim1 .pWrapC :: rest)
      = checkSeq sigs r { W with σ := [VTy.complN (typeOfV v)] :: σ' } rest := by
  have hco : complOnly [typeOfV v] = Bool.false := by
    cases hv : typeOfV v with
    | complN p | complT =>
        rw [hv] at hbar
        simp [isBareVTy] at hbar
    | anyValue _ | isValue _ | desc _ | notPresent =>
        simp only [complOnly, hv, Bool.false_and, Bool.and_false]
  have hn : ¬(Bool.false = Bool.true) := by simp
  simp only [checkSeq, step1, hσ, hco, if_neg hn,
    bareSlot, hbar, Option.map_some, List.map, forkTC, List.foldl,
    mergeTC_noFlows]

theorem checkSeq_pThrowC {sigs : SigTable} {r : Ty} {W : World} {v : JSValue}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [typeOfV v] :: σ') :
    checkSeq sigs r W (.kPrim1 .pThrowC :: rest)
      = checkSeq sigs r { W with σ := [VTy.complT] :: σ' } rest := by
  simp only [checkSeq, step1, hσ, complOnly, complNormals, complHasThrow, List.filterMap_cons, List.filterMap_nil, List.any_cons, List.any_nil, Bool.true_or, List.isEmpty_cons, ite_true, if_true, Bool.false_or, Bool.true_and, List.cons_append, List.nil_append, forkTC, List.foldl, mergeTC_noFlows]

theorem isBareVTy_normalizeAtom (η : HeapCallableTy) (a : VTy) :
    isBareVTy (normalizeAtom η a) = isBareVTy a := by
  cases a with
  | complN p => rfl
  | isValue v =>
      cases v with
      | obj loc => rfl
      | undefined | null | boolean _ | number _ | str _ | listV _
        | descV _ | compl _ _ => rfl
  | complT | anyValue _ | desc _ | notPresent => rfl

theorem checkSeq_pThrowC_slot {sigs : SigTable} {r : Ty} {W : World} {t : VTy}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [t] :: σ') :
    checkSeq sigs r W (.kPrim1 .pThrowC :: rest)
      = checkSeq sigs r { W with σ := [VTy.complT] :: σ' } rest := by
  simp only [checkSeq, step1, hσ, complOnly, complNormals, complHasThrow, List.filterMap_cons, List.filterMap_nil, List.any_cons, List.any_nil, Bool.true_or, List.isEmpty_cons, ite_true, if_true, Bool.false_or, Bool.true_and, List.cons_append, List.nil_append, forkTC, List.foldl, mergeTC_noFlows]

theorem checkSeq_pWrapC_slot {sigs : SigTable} {r : Ty} {W : World} {t : VTy}
    {σ' : List Ty} {rest : List Instr} (hσ : W.σ = [t] :: σ')
    (hbar : isBareVTy t = Bool.true) :
    checkSeq sigs r W (.kPrim1 .pWrapC :: rest)
      = checkSeq sigs r { W with σ := [VTy.complN t] :: σ' } rest := by
  have hco : complOnly [t] = Bool.false := by
    cases hv : t with
    | complN p | complT =>
        rw [hv] at hbar
        simp [isBareVTy] at hbar
    | anyValue _ | isValue _ | desc _ | notPresent =>
        simp only [complOnly, hv, Bool.false_and, Bool.and_false]
  have hn : ¬(Bool.false = Bool.true) := by simp
  simp only [checkSeq, step1, hσ, hco, if_neg hn,
    bareSlot, hbar, Option.map_some, List.map, forkTC, List.foldl,
    mergeTC_noFlows]

/- ## Proof layer VII: the completion-protocol sr arms

    The machine is compl-as-value; the bridge is the pointwise
    singleton map (typeOfV completion-aware). Each arm is the
    identity transported across frameChecks. -/

theorem merge_vacOk_partial {sigs : SigTable} {r : Ty} {W : World} {seq : List Instr}
    {fb : Flows}
    (h : mergeTC vacOk (checkSeq sigs r W seq) = TCResult.flows fb)
    (ht : partialTerminal fb = Bool.true) :
    ∃ fbr, checkSeq sigs r W seq = TCResult.flows fbr ∧
      partialTerminal fbr = Bool.true := by
  cases hres : checkSeq sigs r W seq with
  | reject s w =>
      have hrej : mergeTC vacOk (TCResult.reject s w) = TCResult.reject s w := rfl
      rw [hres, hrej] at h
      exact TCResult.noConfusion h
  | flows fbr =>
      refine ⟨fbr, rfl, ?_⟩
      have hmerge : mergeTC vacOk (TCResult.flows fbr)
          = TCResult.flows
              { exits := Bool.false || fbr.exits, throws := Bool.false || fbr.throws,
                falls := [] ++ fbr.falls,
                diverges := Bool.false || fbr.diverges,
                assumes := [] ++ fbr.assumes } := rfl
      rw [hres, hmerge] at h
      have hinj := TCResult.flows.inj h
      subst hinj
      exact ht

/-- kIte on a DECIDED singleton verdict: the fold is exactly the
    vacOk-merge of the chosen branch's continuation. -/
theorem checkSeq_kIte_true {sigs : SigTable} {r : Ty} {W : World} {t e : List Instr}
    {rest : List Instr} {σ' : List Ty}
    (hσ : W.σ = [.isValue (.boolean Bool.true)] :: σ') :
    checkSeq sigs r W (.kIte t e :: rest)
      = mergeTC vacOk (checkSeq sigs r { W with σ := σ' } (t ++ rest)) := by
  simp only [checkSeq, hσ, List.foldl]

theorem checkSeq_kIte_false {sigs : SigTable} {r : Ty} {W : World} {t e : List Instr}
    {rest : List Instr} {σ' : List Ty}
    (hσ : W.σ = [.isValue (.boolean Bool.false)] :: σ') :
    checkSeq sigs r W (.kIte t e :: rest)
      = mergeTC vacOk (checkSeq sigs r { W with σ := σ' } (e ++ rest)) := by
  simp only [checkSeq, hσ, List.foldl]

theorem checkSeq_kRepeatTest_false {sigs : SigTable} {r : Ty} {W : World}
    {c : Expr} {body rest : List Instr} {σ' : List Ty}
    (hσ : W.σ = [.isValue (.boolean Bool.false)] :: σ')
    (hnil : σ' = []) :
    checkSeq sigs r W (.kRepeatTest c body :: rest)
      = mergeTC vacOk (checkSeq sigs r { W with σ := σ' } rest) := by
  simp only [checkSeq, hσ, popTy, tmoves, tmovesV,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, reduceIte,
    checkRepeatTestAux, boolBranchTC, List.foldl_cons, List.foldl_nil,
    mergeTC, vacOk]
  simp only [tagOf, Bool.or_false, Bool.true_and, reduceIte]
  simp
  subst hnil
  rfl

/-- sr_kIte: one machine step through a decided verdict commutes
    with the checker's dispatch. -/
theorem sr_kIte_loud {sigs : SigTable} {η : HeapCallableTy} {t e : List Instr}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»} {v : JSValue}
    (hv : ∀ b, v ≠ JSValue.boolean b)
    (h : frameOk sigs η none ⟨.kIte t e :: rest, env, v :: eval, ret⟩) : False := by
  obtain ⟨-, hchk⟩ := h
  rw [frameChecks] at hchk
  simp only [frameWorld, List.map_cons] at hchk
  have hrej : checkSeq sigs (sigRetTy sigs ret)
      { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV v)]
          :: eval.map (fun v => [normalizeAtom η (typeOfV v)])} (.kIte t e :: rest)
      = TCResult.reject (.kIte t e) "kIte: verdict is not boolean" := by
    cases v with
    | undefined => simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | null => simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | boolean b => exact absurd rfl (hv b)
    | number n => simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | str s => simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | listV l => simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | obj o =>
        simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | descV d => simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
    | compl b pv =>
        cases b <;> simp only [checkSeq, typeOfV, normalizeAtom, List.foldl, vacOk, mergeTC]
  rw [hrej] at hchk
  exact hchk

/- ## Proof layer XVII: frameTyped (the type-machine judgement) and
    its step transfers. The abstraction function is frameWorld
    (defined with the bridge, above). -/

/-- The type machine accepts the abstracted frame: no exploration
    path falls off the end (partial correctness — paths may diverge). -/
def frameTyped (sigs : SigTable) (η : HeapCallableTy) (r : Ty)
    (f : Fr) : Prop :=
  match checkSeq sigs r (frameWorld η f) f.stmts with
  | .flows fb => partialTerminal fb = Bool.true  -- every world returns
  | _ => False

theorem frameTyped_eq_frameChecks (sigs : SigTable) (η : HeapCallableTy)
    (f : Fr) :
    frameTyped sigs η (sigRetTy sigs f.ret) f
      = frameChecks sigs η f := rfl

/-- kIte transfer: dispatching the singleton verdict atom equals the
    machine's jump. -/
theorem frameTyped_kIte {sigs : SigTable} {η : HeapCallableTy} {b : Bool}
    {t e : List Instr}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»} {r : Ty}
    (h : frameTyped sigs η r ⟨.kIte t e :: rest, env, .boolean b :: eval, ret⟩) :
    frameTyped sigs η r ⟨(if b then t else e) ++ rest, env, eval, ret⟩ := by
  simp only [frameTyped, frameWorld, Fr.stmts, Fr.env, Fr.eval, List.map_cons] at h ⊢
  cases hb : b with
  | true =>
      rw [hb] at h
      have hslot : [normalizeAtom η (typeOfV (JSValue.boolean Bool.true))]
          = [VTy.isValue (JSValue.boolean Bool.true)] := rfl
      rw [hslot] at h
      rw [checkSeq_kIte_true rfl] at h
      rw [if_pos rfl]
      cases hres : checkSeq sigs r
          { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) } (t ++ rest) with
      | reject s w =>
          have hrej : mergeTC vacOk (TCResult.reject s w) = TCResult.reject s w := rfl
          rw [hres, hrej] at h
          exact h.elim
      | flows fbr =>
          cases hm : mergeTC vacOk (checkSeq sigs r
              { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) } (t ++ rest)) with
          | reject s w =>
              rw [hm] at h
              exact h.elim
          | flows fbm =>
              rw [hm] at h
              obtain ⟨fbr', hfb, htr⟩ := merge_vacOk_partial hm h
              have hbr' : fbr' = fbr := TCResult.flows.inj (hfb.symm.trans hres)
              subst hbr'
              exact htr
  | false =>
      rw [hb] at h
      have hslot : [normalizeAtom η (typeOfV (JSValue.boolean Bool.false))]
          = [VTy.isValue (JSValue.boolean Bool.false)] := rfl
      rw [hslot] at h
      rw [checkSeq_kIte_false rfl] at h
      rw [if_neg (by decide)]
      cases hres : checkSeq sigs r
          { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) } (e ++ rest) with
      | reject s w =>
          have hrej : mergeTC vacOk (TCResult.reject s w) = TCResult.reject s w := rfl
          rw [hres, hrej] at h
          exact h.elim
      | flows fbr =>
          cases hm : mergeTC vacOk (checkSeq sigs r
              { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) } (e ++ rest)) with
          | reject s w =>
              rw [hm] at h
              exact h.elim
          | flows fbm =>
              rw [hm] at h
              obtain ⟨fbr', hfb, htr⟩ := merge_vacOk_partial hm h
              have hbr' : fbr' = fbr := TCResult.flows.inj (hfb.symm.trans hres)
              subst hbr'
              exact htr

set_option maxHeartbeats 1000000 in
/-- kRepeatWhile transfer for a condition handled by the generic
    expression-summary arm: the checker's fused loop summary is exactly
    the macro-expansion `kEval c; kRepeatTest c body`. -/
theorem frameTyped_kRepeatWhile_generic
    {sigs : SigTable} {η : HeapCallableTy} {r : Ty}
    {c : Expr} {body rest : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»}
    (h1 : ∀ x, c = Expr.varNotPresent x → False)
    (h2 : ∀ x, c = (Expr.nv x).isObject → False)
    (h3 : ∀ x, c = (Expr.nv x).isNotObject → False)
    (h4 : ∀ x, c = (Expr.nv x).isNotUndefined → False)
    (h5 : ∀ x, c = (Expr.nv x).isU → False)
    (h6 : ∀ x, c = (Expr.nv x).hasCall → False)
    (h7 : ∀ x, c = (Expr.nv x).hasCtor → False)
    (h8 : ∀ x, c = (Expr.nv x).isNull → False)
    (h9 : ∀ x, c = (Expr.nv x).isNullOrUnd → False)
    (h10 : ∀ x, c = Expr.isBoolVal true (Expr.nv x) → False)
    (h11 : ∀ x, c = Expr.isBoolVal false (Expr.nv x) → False)
    (h12 : ∀ s x, c = Expr.isStrVal s (Expr.nv x) → False)
    (h13 : ∀ x, c = (Expr.nv x).isNormalC → False)
    (h14 : ∀ x, c = (Expr.nv x).isThrowC → False)
    (h15 : ∀ x, c = (Expr.nv x).isCompletion → False)
    (h16 : ∀ ty x, c = Expr.isType ty (Expr.nv x) → False)
    (h17 : ∀ nm x, c = Expr.hasField nm (Expr.nv x) → False)
    (h18 : ∀ b f x, c = Expr.isBoolVal b (Expr.call f [Expr.nv x]) → False)
    (h : frameTyped sigs η r ⟨.kRepeatWhile c body :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨.kEval c :: .kRepeatTest c body :: rest, env, eval, ret⟩ := by
  simp only [frameTyped, frameWorld, Fr.stmts, Fr.env, Fr.eval] at h ⊢
  simp only [checkSeq.eq_22] at h
  simp only [checkSeq.eq_23 sigs r
      ({ η := η, Γ := envTyOf η env, σ := List.map (fun v => [normalizeAtom η (typeOfV v)]) eval } : World) c
      (.kRepeatTest c body :: rest)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18]
  cases hev : eval with
  | nil =>
      subst hev
      simp only [List.map_nil] at h ⊢
      simp only [checkRepeatWhileAux] at h
      cases ht : typeOfE sigs (envTyOf η env) c with
      | none => simp [ht, markThrow] at h
      | some t =>
          simp only [ht] at h ⊢
          cases hb : tmoves (normalizeTy η t) [.anyValue .bool] with
          | false => simp [hb, markThrow] at h
          | true =>
              rw [hb] at h
              simp only [checkSeq.eq_28] at ⊢
              simp only [popTy, hb, reduceIte, List.cons_append, List.nil_append,
                checkRepeatTestAux, ht]
              exact h
  | cons v eval' =>
      subst hev
      simp only [List.map_cons, checkRepeatWhileAux] at h
      exact h.elim

/-- kRepeatTest transfer on the concrete false verdict: the loop
    leaves the tail exactly as the machine does. -/
theorem frameTyped_kRepeatTest_false {sigs : SigTable} {η : HeapCallableTy}
    {r : Ty} {c : Expr} {body rest : List Instr}
    {env : Env} {eval' : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kRepeatTest c body :: rest, env,
      .boolean Bool.false :: eval', ret⟩) :
    frameTyped sigs η r ⟨rest, env, eval', ret⟩ := by
  simp only [frameTyped, frameWorld, Fr.stmts, Fr.env, Fr.eval, List.map_cons] at h ⊢
  cases hev : eval' with
  | nil =>
      subst hev
      simp only [normalizeAtom, typeOfV, List.map_nil] at h ⊢
      rw [checkSeq_kRepeatTest_false rfl rfl] at h
      cases hm : mergeTC vacOk
          (checkSeq sigs r { η := η, Γ := envTyOf η env, σ := [] } rest) with
      | reject s w => rw [hm] at h; exact h.elim
      | flows fb =>
          obtain ⟨fbr, hres, hterm⟩ := merge_vacOk_partial hm
            (by rw [hm] at h; exact h)
          rw [hres]
          exact hterm
  | cons v eval'' =>
      rw [hev] at h
      simp only [checkSeq, List.map_cons, popTy, tmoves, tmovesV,
        List.all_cons, List.all_nil, List.any_cons, List.any_nil, tagOf,
        normalizeAtom, typeOfV, Bool.or_false, Bool.true_and] at h
      simp at h

/-- The loud kIte states: the type machine rejects an empty or
    non-boolean verdict slot. -/
theorem frameTyped_kIte_reject_nil {sigs : SigTable} {η : HeapCallableTy} {r : Ty}
    {t e : List Instr}
    {rest : List Instr} {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kIte t e :: rest, env, [], ret⟩ = False := by
  simp only [frameTyped, frameWorld, List.map, checkSeq]

theorem frameTyped_kIte_reject_nonbool {sigs : SigTable} {η : HeapCallableTy}
    {r : Ty} {t e : List Instr}
    {rest : List Instr} {env : Env} {eval' : List JSValue} {ret : «String»} {v : JSValue}
    (hv : ∀ b, v ≠ JSValue.boolean b) :
    frameTyped sigs η r ⟨.kIte t e :: rest, env, v :: eval', ret⟩ = False := by
  cases v with
  | boolean b => exact absurd rfl (hv b)
  | undefined | null | number _ | str _ | obj _ | listV _ | descV _ =>
      simp only [frameTyped, frameWorld, List.map, List.map_cons, typeOfV,
        normalizeAtom, checkSeq,
        List.foldl_cons, List.foldl_nil, mergeTC]
      rfl
  | compl a b =>
      cases a <;>
        simp only [frameTyped, frameWorld, List.map, List.map_cons, typeOfV,
          normalizeAtom, checkSeq,
          List.foldl_cons, List.foldl_nil, mergeTC]
      all_goals rfl

/-- kPop transfer. -/
theorem frameTyped_kPop {sigs : SigTable} {η : HeapCallableTy} {w : JSValue}
    {rest : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»} {r : Ty}
    (h : frameTyped sigs η r ⟨.kPop :: rest, env, w :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, eval, ret⟩ := by
  simp only [frameTyped, frameWorld, Fr.stmts, Fr.env, Fr.eval, List.map_cons] at h ⊢
  rw [checkSeq_kPop rfl] at h
  exact h

theorem frameTyped_kPop_reject_nil {sigs : SigTable} {η : HeapCallableTy} {r : Ty}
    {rest : List Instr}
    {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kPop :: rest, env, [], ret⟩ = False := by
  simp only [frameTyped, frameWorld, List.map, checkSeq, step1]

/-- kSet transfer. -/
theorem frameTyped_kSet {sigs : SigTable} {η : HeapCallableTy} {x : «String»}
    {w : JSValue} {rest : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»} {r : Ty}
    (h : frameTyped sigs η r ⟨.kSet x :: rest, env, w :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, (x, w) :: env, eval, ret⟩ := by
  simp only [frameTyped, frameWorld, Fr.stmts, Fr.env, Fr.eval, List.map_cons] at h ⊢
  rw [checkSeq_kSet rfl] at h
  rw [envTyOf_cons]
  exact h

theorem frameTyped_kSet_reject_nil {sigs : SigTable} {η : HeapCallableTy} {r : Ty}
    {x : «String»} {rest : List Instr}
    {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kSet x :: rest, env, [], ret⟩ = False := by
  simp only [frameTyped, frameWorld, List.map, checkSeq, step1]

/-- kEval of a literal — ALL value shapes (compl literals use the
    checker's dedicated push arms; everything else the generic one). -/
theorem frameTyped_kEval_const {sigs : SigTable} {η : HeapCallableTy} {v : JSValue}
    {rest : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»} {r : Ty}
    (h : frameTyped sigs η r ⟨.kEval (.const v) :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, Fr.stmts, Fr.env, Fr.eval, List.map_cons] at h ⊢
  have hok : ∀ vs, v = JSValue.listV vs →
      (vs.all (fun w => tmoves [typeOfV w] anyT)) = Bool.true := by
    intro vs hvs
    subst hvs
    cases hbb : (vs.all (fun w => tmoves [typeOfV w] anyT)) with
    | true => rfl
    | false =>
        have hn : typeOfE sigs (envTyOf η env)
            (Expr.const (JSValue.listV vs)) = none := by
          rw [typeOfE, if_neg (by rw [hbb]; simp)]
        simp only [checkSeq, hn] at h
  rw [checkSeq_kEval_const hok] at h
  exact h

/- ## Proof layer XVIII: THE SR_arm PREDICATE and the arm theorems

    SR_arm h s r, literally as specified: s is ANY value machine
    state, r ANY destiny.
      pre     = h inserted as the next step before s
      pre_t   = the typed abstraction of pre (frameWorld, inside
                frameTyped/frameChecks — no new abstraction functions)
      post    = fstep reg pre (the machine computes it — never
                transcribed)
      post_t  = the typed abstraction of post
    SR_arm h s r = registry premise → (pre_t inside r) →
                   (post_t inside r).

    stateTyped is the honest state abstraction: every frame at its
    OWN destiny (machineRet ties the bottom frame's destiny to r);
    the frame DIRECTLY UNDER a running callee carries the
    UNION-ANTICIPATED judgment — literally what the caller's own
    kCall check established (complTy of the callee's declared
    judgement pushed on the caller's stack) — so the kCall arm
    transfers it VERBATIM, no monotonicity needed. The refinement
    (anticipated union → delivered singleton) is the kRet arm's
    business. -/

/-- Insert h as the next instruction of the head frame (identity on
    done/fell — no head frame to extend). -/
def withHead (h : Instr) (m : FM) : FM :=
  match m with
  | .frames (f :: fs) heap nl =>
      .frames ({ f with stmts := h :: f.stmts } :: fs) heap nl
  | _ => m

/-- Judgment for a frame DIRECTLY UNDER a running callee: the
    union-anticipated check — exactly what the caller's own kCall
    check established. -/
def frameOkUnder (sigs : SigTable) (η : HeapCallableTy)
    (callee : «String») (f : Fr) : Prop :=
  match checkSeq sigs (sigRetTy sigs f.ret)
    { η := η, Γ := envTyOf η f.env, σ := complTy (sigCompls sigs callee)
          :: f.eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
    f.stmts with
  | .flows fb => partialTerminal fb = Bool.true
  | _ => False

/-- Each frame at its own destiny; the frame under f anticipates
    f's declared completions. -/
def framesTypedFrom (η : HeapCallableTy) (sigs : SigTable)
    (above : Option «String») : List Fr → Prop
  | [] => True
  | f :: fs =>
      (match above with
       | none => frameChecks sigs η f
       | some n => frameOkUnder sigs η n f)
      ∧ framesTypedFrom η sigs (some f.ret) fs

/-- The type machine's judgment on a WHOLE value state: every frame
    typed (heads at own destinies, under-callees anticipated), the
    bottom frame's destiny = r, the final answer inside r, stuck
    states untyped. The heap typing is carried with the frame typing:
    its callability projection is exactly the η used by checkSeq. -/
def stateTyped (sigs : SigTable) (η : HeapCallableTy) (r : Ty)
    (m : FM) : Prop :=
  match m with
  | .frames [] _ _ => False
  | .frames (f :: fs) heap nl =>
      heapCallabilityOk heap η
      ∧ heapOk heap nl (f :: fs)
      ∧ framesWf heap nl (f :: fs)
      ∧ framesTypedFrom η sigs none (f :: fs)
      ∧ machineRet sigs (f :: fs) = r
  | .fdone v _ heap _ _ =>
      tmoves [normalizeAtom η (typeOfV v)] r = Bool.true
  | .fell _ _ _ _ => False

/-- THE SR PREDICATE — one shape; every arm theorem instantiates it.
    The registry premise is part of the predicate: the callee's
    body is the one thing the caller's check never sees, so the
    kCall arm draws its post-frame typing from the registry's
    certificates. -/

def slotClosed (p : Ty) : Prop :=
  ∀ {t' t : Ty}, slotLe t' t → tmoves t' p = Bool.true → tmoves t p = Bool.true

theorem leTy_up_closed {ts' ts ps : List Ty} (hslots : slotsLe ts' ts)
    (hps : ∀ p ∈ ps, slotClosed p) (hle : leTy ts' ps = Bool.true) :
    leTy ts ps = Bool.true := by
  revert ps
  induction ts' generalizing ts with
  | nil =>
      intro ps hps hle
      cases ts with
      | nil => cases ps <;> simp [leTy] at hle ⊢
      | cons t ts => cases hslots
  | cons t' ts' ih =>
      intro ps hps hle
      cases ts with
      | nil => cases hslots
      | cons t ts =>
          obtain ⟨hslot, hslots'⟩ := hslots
          cases ps with
          | nil => simp [leTy] at hle
          | cons p ps =>
              simp only [leTy] at hle ⊢
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _) |>.mp hle
              have h1' : tmoves t p = Bool.true := hps p (by simp) hslot h1
              have h2' : leTy ts ps = Bool.true :=
                ih hslots' (fun q hq => hps q (by simp [hq])) h2
              exact (Bool.and_eq_true _ _) |>.mpr ⟨h1', h2'⟩

def atomStable : VTy → Prop
  | .anyValue .desc => False
  | .complN p => atomStable p
  | _ => True

def tyStable (t : Ty) : Prop := ∀ a ∈ t, atomStable a

theorem atomCov_flat_intro {η : HeapCallableTy} {a' a : VTy}
    (hmove : tmovesV a' a = Bool.true) (hdec : decAgree η a' a)
    (hne : ¬ ∃ p q, a' = .complN p ∧ a = .complN q) :
    atomCov η a' a := by
  cases a' with
  | complN p =>
      cases a with
      | complN q => exact absurd ⟨p, q, rfl, rfl⟩ hne
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [atomCov]
          exact ⟨hmove, hdec, True.intro⟩
  | complT | anyValue _ | isValue _ | desc _ | notPresent =>
      cases a with
      | complN q | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp only [atomCov]
          exact ⟨hmove, hdec, True.intro⟩

theorem atomCov_of_stable {η : HeapCallableTy} {a' a : VTy}
    (hnorm : normalizeAtom η a' = a') (hmove : tmovesV a' a = Bool.true)
    (hstable : atomStable a) : atomCov η a' a := by
  cases a with
  | anyValue c =>
      cases c with
      | desc => exact absurd hstable (by simp [atomStable])
      | undef | null | bool | num | str | obj callable | list =>
          refine atomCov_flat_intro hmove ?_ (by
            intro ⟨p, q, heq, heq2⟩
            simp_all)
          intro f dec hf
          cases a' with
          | complN p | complT | desc fs | notPresent =>
              simp_all [predDecide, tmovesV, tagOf]
          | isValue v =>
              cases v with
              | obj loc => simp [normalizeAtom] at hnorm
              | undefined | null | boolean _ | number _ | str _
                | listV _ | descV _ | compl _ _ =>
                  unfold predDecide at hf
                  split at hf
                  all_goals first
                    | (injection hf with hdec
                       subst hdec
                       simp_all [isCallableAtom, tmovesV, tagOf])
                    | cases hf
          | anyValue c' =>
              cases c' with
              | desc => simp_all [tmovesV, tagOf]
              | undef | null | bool | num | str | obj callable | list =>
                  simp_all [predDecide, isCallableAtom, tmovesV]
  | complN p =>
      cases a' with
      | complN p' =>
          have hpnorm : normalizeAtom η p' = p' := by
            simpa [normalizeAtom] using hnorm
          have hp : tmovesV p' p = Bool.true := by
            simpa [tmovesV] using hmove
          exact atomCov_complN_of (atomCov_of_stable hpnorm hp hstable)
      | complT | anyValue _ | isValue _ | desc _ | notPresent =>
          simp [tmovesV] at hmove
  | complT | isValue _ | desc _ | notPresent =>
      exact atomCov_flat_intro hmove
        (decAgree_of_pure_cover hmove (by trivial)) (by
          intro ⟨p, q, heq, heq2⟩
          simp_all)

def pendingStable : Pending → Prop
  | .normal t => tyStable t
  | .throw => True

def sigParamsClosed (sigs : SigTable) : Prop :=
  ∀ n ps ret, sigFind sigs n = some (ps, ret) →
    (∀ p ∈ ps, slotClosed p)
      ∧ ∀ c ∈ ret, pendingStable c

/-- kRet inversion: an accepted kRet had a top slot below the
    frame's destiny. -/
theorem checkSeq_kRet_elim {sigs : SigTable} {r : Ty} {W : World}
    {rest : List Instr} {fb : Flows}
    (h : checkSeq sigs r W (.kRet :: rest) = TCResult.flows fb) :
    ∃ t σ', W.σ = t :: σ' ∧ tmoves t r = Bool.true := by
  cases hσ : W.σ with
  | nil =>
      rw [checkSeq, hσ] at h
      cases h
  | cons t σ' =>
      rw [checkSeq, hσ] at h
      cases htr : tmoves t r with
      | false =>
          simp only [htr, reduceIte] at h
          cases h
      | true => exact ⟨t, σ', rfl, htr⟩

def SR_arm (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (h : Instr) (s : FM) (r : Ty) : Prop :=
  registryCertified sigs reg →
    closedRegistry sigs reg →
      sigParamsClosed sigs →
        stateTyped sigs η r (withHead h s) →
          ∃ η', stateTyped sigs η' r (fstep reg (withHead h s))

/- Machine-ret stability: swapping the head frame's non-ret fields
    (a same-frame step) does not change the machine's answer type;
    pushing a frame above does not either. -/
theorem getLast?_cons_cons {x y : Fr} {fs : List Fr} :
    (x :: y :: fs).getLast? = (y :: fs).getLast? := by
  cases fs <;> rfl

theorem machineRet_cons_cons {sigs : SigTable} {x y : Fr} {fs : List Fr} :
    machineRet sigs (x :: y :: fs) = machineRet sigs (y :: fs) := by
  simp only [machineRet, getLast?_cons_cons]

theorem machineRet_head_swap {sigs : SigTable} {s₁ e₁ v₁ s₂ e₂ v₂ : _} {ret : «String»}
    {fs : List Fr} :
    machineRet sigs (⟨s₁, e₁, v₁, ret⟩ :: fs)
      = machineRet sigs (⟨s₂, e₂, v₂, ret⟩ :: fs) := by
  cases fs <;> simp [machineRet]

/-- The bridge commutes with zip: the machine's env-zipping is the
    certificate's Γ-zipping. -/
theorem envTyOf_zipTy : ∀ (η : HeapCallableTy) (ps : List «String»)
    (vs : List JSValue),
    envTyOf η (ps.zip vs)
      = zipTy ps (vs.map (fun v => [normalizeAtom η (typeOfV v)])) := by
  intro η ps
  induction ps with
  | nil => intro vs; cases vs <;> simp [envTyOf, zipTy]
  | cons p pst ih =>
      intro vs
      cases vs with
      | nil => simp [List.zip, envTyOf, zipTy]
      | cons v vt =>
          show envTyOf η ((p, v) :: pst.zip vt)
            = (p, [normalizeAtom η (typeOfV v)])
                :: zipTy pst (vt.map (fun v => [normalizeAtom η (typeOfV v)]))
          rw [envTyOf_cons, ih]

def frameLocs (f : Fr) : List Nat :=
  f.eval.flatMap locsOf ++ (f.env.map Prod.snd).flatMap locsOf

theorem heapOk_cons_intro {heap : Heap} {nl : Nat} {f : Fr} {fs : List Fr}
    (hhead : ∀ l ∈ frameLocs f, l < nl ∧ (heap l).isSome = Bool.true)
    (htl : heapOk heap nl fs) : heapOk heap nl (f :: fs) := ⟨hhead, htl⟩

theorem heapOk_cons_elim {heap : Heap} {nl : Nat} {f : Fr} {fs : List Fr}
    (h : heapOk heap nl (f :: fs)) :
    (∀ l ∈ frameLocs f, l < nl ∧ (heap l).isSome = Bool.true)
      ∧ heapOk heap nl fs := h

theorem heapOk_cons_mono {heap : Heap} {nl : Nat} {f g : Fr} {fs : List Fr}
    (hsub : ∀ l ∈ frameLocs g, l ∈ frameLocs f)
    (h : heapOk heap nl (f :: fs)) : heapOk heap nl (g :: fs) :=
  ⟨fun l hl => h.1 l (hsub l hl), h.2⟩

theorem mem_frameLocs_cons_eval {stmts : List Instr} {env : Env} {v : JSValue}
    {eval : List JSValue} {ret : «String»} {l : Nat}
    (h : l ∈ frameLocs ⟨stmts, env, v :: eval, ret⟩) :
    l ∈ locsOf v ∨ l ∈ (List.flatMap locsOf eval
      ++ List.flatMap locsOf (List.map Prod.snd env)) := by
  have h1 : l ∈ (locsOf v ++ List.flatMap locsOf eval)
      ++ List.flatMap locsOf (List.map Prod.snd env) := h
  rcases List.mem_append.mp h1 with h1 | h1
  · rcases List.mem_append.mp h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_append.mpr (Or.inl h1))
  · exact Or.inr (List.mem_append.mpr (Or.inr h1))

theorem mem_frameLocs_eval_rest {i : Instr} {stmts : List Instr} {env : Env}
    {w : JSValue} {eval : List JSValue} {ret : «String»} {l : Nat}
    (h : l ∈ frameLocs ⟨stmts, env, eval, ret⟩) :
    l ∈ (locsOf w ++ List.flatMap locsOf eval)
      ++ List.flatMap locsOf (List.map Prod.snd env) := by
  have h1 : l ∈ List.flatMap locsOf eval
      ++ List.flatMap locsOf (List.map Prod.snd env) := h
  rcases List.mem_append.mp h1 with h1 | h1
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
  · exact List.mem_append.mpr (Or.inr h1)

theorem mem_frameLocs_env_exchange {i : Instr} {stmts : List Instr} {x : «String»}
    {env : Env} {w : JSValue} {eval : List JSValue} {ret : «String»} {l : Nat}
    (h : l ∈ frameLocs ⟨stmts, (x, w) :: env, eval, ret⟩) :
    l ∈ (locsOf w ++ List.flatMap locsOf eval)
      ++ List.flatMap locsOf (List.map Prod.snd env) := by
  have h1 : l ∈ List.flatMap locsOf eval
      ++ (locsOf w ++ List.flatMap locsOf (List.map Prod.snd env)) := h
  rcases List.mem_append.mp h1 with h1 | h1
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
  · rcases List.mem_append.mp h1 with h1 | h1
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
    · exact List.mem_append.mpr (Or.inr h1)

theorem mem_locsList : ∀ {vs : List JSValue} {l : Nat},
    l ∈ locsList vs → ∃ v ∈ vs, l ∈ locsOf v := by
  intro vs
  induction vs with
  | nil => intro l h; simp [locsList] at h
  | cons v vs' ih =>
      intro l h
      simp only [locsList, List.mem_append] at h
      rcases h with h | h
      · exact ⟨v, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨v', hv', hl⟩ := ih h
        exact ⟨v', List.mem_cons.mpr (Or.inr hv'), hl⟩

theorem mem_locsList_of_flatMap : ∀ (vs : List JSValue) (l : Nat),
    l ∈ vs.flatMap locsOf → l ∈ locsList vs := by
  intro vs
  induction vs with
  | nil => intro l h; rcases List.mem_flatMap.mp h with ⟨v, hv, _⟩; cases hv
  | cons v rest ih =>
      intro l h
      rcases List.mem_flatMap.mp h with ⟨v', hv', hl⟩
      rcases List.mem_cons.mp hv' with rfl | hv''
      · simp only [locsList]
        exact List.mem_append.mpr (Or.inl hl)
      · simp only [locsList]
        exact List.mem_append.mpr (Or.inr (ih l (List.mem_flatMap.mpr ⟨v', hv'', hl⟩)))

theorem heapOk_drop_eval {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {env : Env} {w : JSValue} {eval : List JSValue} {ret : «String»} {fs : List Fr}
    (h : heapOk heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, eval, ret⟩ :: fs) :=
  heapOk_cons_mono (g := ⟨stmts, env, eval, ret⟩) (by
    intro l hl
    show l ∈ frameLocs ⟨i :: stmts, env, w :: eval, ret⟩
    exact mem_frameLocs_eval_rest (i := i) (w := w) hl) h

theorem heapOk_push_eval {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {env : Env} {v : JSValue} {eval : List JSValue} {ret : «String»} {fs : List Fr}
    (hv : ∀ l ∈ locsOf v, l < nl ∧ (heap l).isSome = Bool.true)
    (h : heapOk heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs) :=
  heapOk_cons_intro (f := ⟨stmts, env, v :: eval, ret⟩) (by
    intro l hl
    rcases mem_frameLocs_cons_eval hl with hl | hl
    · exact hv l hl
    · exact h.1 l hl) h.2

theorem heapOk_push_env {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {x : «String»} {env : Env} {w : JSValue} {eval : List JSValue} {ret : «String»}
    {fs : List Fr}
    (h : heapOk heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, (x, w) :: env, eval, ret⟩ :: fs) :=
  heapOk_cons_intro (f := ⟨stmts, (x, w) :: env, eval, ret⟩) (by
    intro l hl
    exact h.1 l (mem_frameLocs_env_exchange (i := i) hl)) h.2

theorem zip_snd_mem {α β : Type} : ∀ (xs : List α) (ys : List β)
    {x : α} {y : β}, (x, y) ∈ List.zip xs ys → y ∈ ys := by
  intro xs
  induction xs with
  | nil => intro ys x y h; simp [List.zip] at h
  | cons a xs ih =>
      intro ys x y h
      cases ys with
      | nil => simp [List.zip] at h
      | cons b ys =>
          have h1 : (x, y) = (a, b) ∨ (x, y) ∈ List.zip xs ys := by
            simpa [List.zip] using h
          rcases h1 with h1 | h1
          · injection h1 with h1 h2
            subst h1
            subst h2
            simp
          · have h2 : y ∈ ys := ih ys h1
            simp [h2]

theorem mem_flatMap_of_mem_drop {eval : List JSValue} {n : Nat} {l : Nat}
    (h : l ∈ (eval.drop n).flatMap locsOf) : l ∈ eval.flatMap locsOf := by
  obtain ⟨v, hv, hl⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v, List.mem_of_mem_drop hv, hl⟩

theorem mem_flatMap_of_mem_take {eval : List JSValue} {n : Nat} {l : Nat}
    (h : l ∈ (eval.take n).flatMap locsOf) : l ∈ eval.flatMap locsOf := by
  obtain ⟨v, hv, hl⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v, List.mem_of_mem_take hv, hl⟩

theorem heapOk_swap_head {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {env : Env} {v w : JSValue} {eval : List JSValue} {ret : «String»} {fs : List Fr}
    (hvl : locsOf v = locsOf w)
    (h : heapOk heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs) :=
  heapOk_cons_mono (f := ⟨i :: stmts, env, w :: eval, ret⟩)
    (g := ⟨stmts, env, v :: eval, ret⟩) (by
      intro l hl
      have h1 : l ∈ (locsOf v ++ List.flatMap locsOf eval)
          ++ List.flatMap locsOf (List.map Prod.snd env) := hl
      rcases List.mem_append.mp h1 with h1 | h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (by rw [← hvl]; exact h1))))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
      · exact List.mem_append.mpr (Or.inr h1)) h

theorem heapOk_bool_swap {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {env : Env} {w : JSValue} {eval : List JSValue} {ret : «String»} {fs : List Fr}
    {b : Bool}
    (h : heapOk heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, .boolean b :: eval, ret⟩ :: fs) :=
  heapOk_cons_mono (f := ⟨i :: stmts, env, w :: eval, ret⟩)
    (g := ⟨stmts, env, .boolean b :: eval, ret⟩) (by
      intro l hl
      have h1 : l ∈ (locsOf (JSValue.boolean b) ++ List.flatMap locsOf eval)
          ++ List.flatMap locsOf (List.map Prod.snd env) := hl
      have hnil : locsOf (JSValue.boolean b) = [] := by simp [locsOf]
      rw [hnil] at h1
      rcases List.mem_append.mp h1 with h1 | h1
      · rw [List.nil_append] at h1
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
      · exact List.mem_append.mpr (Or.inr h1)) h

theorem lookup_mem_snd : ∀ {env : Env} {x : «String»} {v : JSValue},
    lookup env x = some v → v ∈ env.map Prod.snd
  | [], _, _, h => by simp [lookup] at h
  | (n, w) :: rest, x, v, h => by
      simp only [lookup] at h
      by_cases hnw : n = x
      · rw [if_pos (by simp [hnw])] at h
        obtain rfl := Option.some.inj h
        simp
      · rw [if_neg (by simp [hnw])] at h
        exact List.mem_cons_of_mem _ (lookup_mem_snd h)

theorem framesWf_cons_intro {heap : Heap} {nl : Nat} {f : Fr} {fs : List Fr}
    (hst : instrsWf heap nl f.stmts) (htl : framesWf heap nl fs) :
    framesWf heap nl (f :: fs) := ⟨hst, htl⟩

theorem framesWf_tail {heap : Heap} {nl : Nat} {f : Fr} {fs : List Fr}
    (h : framesWf heap nl (f :: fs)) : framesWf heap nl fs := h.2

theorem framesWf_head_stmts {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»} {fs : List Fr}
    (h : framesWf heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs)) :
    instrsWf heap nl stmts := h.1.2

theorem heapOk_framesWf_push {heap : Heap} {nl : Nat} {i : Instr} {stmts : List Instr}
    {env : Env} {v : JSValue} {eval : List JSValue} {ret : «String»} {fs : List Fr}
    (hv : ∀ l ∈ locsOf v, l < nl ∧ (heap l).isSome = Bool.true)
    (hheap : heapOk heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs))
    (hwf : framesWf heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs)
      ∧ framesWf heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs) :=
  ⟨heapOk_push_eval hv hheap,
    framesWf_cons_intro (f := ⟨stmts, env, v :: eval, ret⟩) hwf.1.2 hwf.2⟩

theorem heapOk_framesWf_push_nolocs {heap : Heap} {nl : Nat} {i : Instr}
    {stmts : List Instr} {env : Env} {v : JSValue} {eval : List JSValue}
    {ret : «String»} {fs : List Fr}
    (hvl : locsOf v = [])
    (hheap : heapOk heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs))
    (hwf : framesWf heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs)
      ∧ framesWf heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs) :=
  heapOk_framesWf_push (fun l hl => absurd hl (by rw [hvl]; simp)) hheap hwf

theorem heapSet_get_ne {heap : Heap} {nl : Nat} {o : JsObj} {l : Nat}
    (hne : l ≠ nl) : heapSet heap nl o l = heap l := by
  simp [heapSet, hne]

theorem heapSet_get_self (heap : Heap) (nl : Nat) (o : JsObj) :
    heapSet heap nl o nl = some o := by
  simp [heapSet]

theorem heapOk_heapSet_succ {heap : Heap} {nl : Nat} {o : JsObj}
    (hobj : objRefs o = []) (hproto : o.proto = none)
    (hdesc : ∀ d ∈ o.props.map Prod.snd, descriptorComplete d) :
    ∀ (fs : List Fr), heapOk heap nl fs → heapOk (heapSet heap nl o) (nl + 1) fs := by
  intro fs
  induction fs with
  | nil =>
      intro h
      refine ⟨?_, ?_⟩
      · intro l hl o' ho'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
        · rw [heapSet_get_ne (Nat.ne_of_lt hlt)] at ho'
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h2 := (h.1 l hlt o' ho').1.1
            simp only [List.all_eq_true] at h2 ⊢
            intro r hr
            have hr2 := h2 r hr
            simp only [decide_eq_true_eq] at hr2 ⊢
            exact ⟨Nat.lt_succ_of_lt hr2.1, by
              rw [heapSet_get_ne (Nat.ne_of_lt hr2.1)]; exact hr2.2⟩
          · intro p hp
            have h2 := (h.1 l hlt o' ho').1.2 p hp
            exact ⟨Nat.lt_succ_of_lt h2.1, by
              rw [heapSet_get_ne (Nat.ne_of_lt h2.1)]; exact h2.2⟩
          · intro d hd
            exact (h.1 l hlt o' ho').2 d hd
        · subst heq
          rw [heapSet_get_self] at ho'
          obtain rfl := Option.some.inj ho'
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hobj]
            simp
          · intro p hp
            rw [hproto] at hp
            cases hp
          · exact hdesc
      · intro l hl
        by_cases heq : l = nl
        · exact absurd (heq ▸ hl) (Nat.not_succ_le_self nl)
        · rw [heapSet_get_ne heq]
          exact h.2 l (Nat.le_trans (Nat.le_succ nl) hl)
  | cons f fs ih =>
      intro h
      refine ⟨?_, ih h.2⟩
      intro l hl
      have h1 := h.1 l hl
      exact ⟨Nat.lt_succ_of_lt h1.1, by
        rw [heapSet_get_ne (Nat.ne_of_lt h1.1)]; exact h1.2⟩

theorem instrsWf_heapSet_succ {heap : Heap} {nl : Nat} {o : JsObj} :
    ∀ (ls : List Instr), instrsWf heap nl ls → instrsWf (heapSet heap nl o) (nl + 1) ls := by
  intro ls h
  rw [instrsWf_iff_locs] at h ⊢
  intro l hl
  have h1 := h l hl
  exact ⟨Nat.lt_succ_of_lt h1.1, by
    rw [heapSet_get_ne (Nat.ne_of_lt h1.1)]; exact h1.2⟩

theorem framesWf_heapSet_succ {heap : Heap} {nl : Nat} {o : JsObj} :
    ∀ (fs : List Fr), framesWf heap nl fs → framesWf (heapSet heap nl o) (nl + 1) fs := by
  intro fs
  induction fs with
  | nil => intro _; exact trivial
  | cons f fs ih =>
      intro h
      exact ⟨instrsWf_heapSet_succ _ h.1, ih h.2⟩

theorem runtimeCallable_heapSet_ne {heap : Heap} {nl : Nat} {o : JsObj} {l : Nat}
    (hne : l ≠ nl) :
    runtimeCallable (heapSet heap nl o) l = runtimeCallable heap l := by
  simp only [runtimeCallable, heapSet_get_ne hne]

theorem runtimeCallable_heapSet_self (heap : Heap) (nl : Nat) (o : JsObj) :
    runtimeCallable (heapSet heap nl o) nl = kindCallable o.kind := by
  simp only [runtimeCallable, heapSet_get_self]

theorem heapOk_framesWf_swap_head {heap : Heap} {nl : Nat} {i : Instr}
    {stmts : List Instr} {env : Env} {v w : JSValue} {eval : List JSValue}
    {ret : «String»} {fs : List Fr}
    (hvl : locsOf v = locsOf w)
    (hheap : heapOk heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs))
    (hwf : framesWf heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs)
      ∧ framesWf heap nl (⟨stmts, env, v :: eval, ret⟩ :: fs) :=
  ⟨heapOk_swap_head hvl hheap,
    framesWf_cons_intro (f := ⟨stmts, env, v :: eval, ret⟩) hwf.1.2 hwf.2⟩

theorem heapOk_framesWf_pushempty {heap : Heap} {nl : Nat} {i : Instr}
    {stmts : List Instr} {env : Env} {w v' : JSValue} {eval : List JSValue}
    {ret : «String»} {fs : List Fr}
    (hv : locsOf v' = [])
    (hheap : heapOk heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs))
    (hwf : framesWf heap nl (⟨i :: stmts, env, w :: eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, v' :: eval, ret⟩ :: fs)
      ∧ framesWf heap nl (⟨stmts, env, v' :: eval, ret⟩ :: fs) :=
  ⟨heapOk_cons_mono (f := ⟨i :: stmts, env, w :: eval, ret⟩)
      (g := ⟨stmts, env, v' :: eval, ret⟩) (by
        intro l hl
        have h1 : l ∈ (locsOf v' ++ List.flatMap locsOf eval)
            ++ List.flatMap locsOf (List.map Prod.snd env) := hl
        rw [hv] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · rw [List.nil_append] at h1
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
        · exact List.mem_append.mpr (Or.inr h1)) hheap,
    framesWf_cons_intro (f := ⟨stmts, env, v' :: eval, ret⟩) hwf.1.2 hwf.2⟩

theorem heapOk_framesWf_stmts_swap {heap : Heap} {nl : Nat} {i j : Instr}
    {stmts stmts' : List Instr} {env : Env} {eval : List JSValue}
    {ret : «String»} {fs : List Fr}
    (hheap : heapOk heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs))
    (hwf : framesWf heap nl (⟨i :: stmts, env, eval, ret⟩ :: fs))
    (hst : instrsWf heap nl (j :: stmts')) :
    heapOk heap nl (⟨j :: stmts', env, eval, ret⟩ :: fs)
      ∧ framesWf heap nl (⟨j :: stmts', env, eval, ret⟩ :: fs) :=
  ⟨heapOk_cons_mono (f := ⟨i :: stmts, env, eval, ret⟩)
      (g := ⟨j :: stmts', env, eval, ret⟩) (fun _ hl => hl) hheap,
    ⟨hst, hwf.2⟩⟩

theorem instrWf_kTestVar {heap : Heap} {nl : Nat} {x : «String»} {pr : Prim} :
    instrWf heap nl (.kTestVar x pr) := by
  intro l hl
  simp only [instrLocs] at hl
  simp at hl

theorem heapOk_framesWf_mkList {heap : Heap} {nl : Nat} {stmts : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»} {fs : List Fr} {n : Nat}
    (hheap : heapOk heap nl (⟨.kMkList n :: stmts, env, eval, ret⟩ :: fs))
    (hwf : framesWf heap nl (⟨.kMkList n :: stmts, env, eval, ret⟩ :: fs)) :
    heapOk heap nl (⟨stmts, env, .listV (eval.take n).reverse :: eval.drop n, ret⟩ :: fs)
      ∧ framesWf heap nl
        (⟨stmts, env, .listV (eval.take n).reverse :: eval.drop n, ret⟩ :: fs) :=
  ⟨heapOk_cons_mono (f := ⟨.kMkList n :: stmts, env, eval, ret⟩)
      (g := ⟨stmts, env, .listV (eval.take n).reverse :: eval.drop n, ret⟩) (by
        intro l hl
        show l ∈ (List.flatMap locsOf eval
          ++ List.flatMap locsOf (List.map Prod.snd env))
        have h1 : l ∈ (locsOf (.listV (List.take n eval).reverse)
            ++ List.flatMap locsOf (List.drop n eval))
            ++ List.flatMap locsOf (List.map Prod.snd env) := hl
        rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · simp only [locsOf] at h1
            obtain ⟨v, hv, hpl⟩ := mem_locsList h1
            exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
              ⟨v, List.mem_of_mem_take (List.mem_reverse.mp hv), hpl⟩))
          · exact List.mem_append.mpr (Or.inl (mem_flatMap_of_mem_drop h1))
        · exact List.mem_append.mpr (Or.inr h1)) hheap,
    framesWf_cons_intro
      (f := ⟨stmts, env, .listV (eval.take n).reverse :: eval.drop n, ret⟩)
      hwf.1.2 hwf.2⟩

theorem heapCallabilityOk_heapSet (heap : Heap) (nl : Nat) (o : JsObj)
    (hord : kindCallable o.kind = Bool.false) (η : HeapCallableTy)
    (hheap : heapCallabilityOk heap η) :
    heapCallabilityOk (heapSet heap nl o)
      (fun l => if l = nl then Bool.false else η l) := by
  intro l
  by_cases hln : l = nl
  · subst hln
    show (if l = l then Bool.false else η l) = runtimeCallable (heapSet heap l o) l
    rw [if_pos rfl, runtimeCallable_heapSet_self, hord]
  · show (if l = nl then Bool.false else η l)
      = runtimeCallable (heapSet heap nl o) l
    rw [if_neg hln, runtimeCallable_heapSet_ne hln]
    exact hheap l

/-- The kIte arm. -/
theorem SR_kIte (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (t e : List Instr) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kIte t e) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kIte t e :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kIte_reject_nil] at h1
              exact h1.elim
          | cons v eval' =>
              cases v with
              | boolean b =>
                  refine ⟨η, hpre.1,
                    heapOk_drop_eval (i := .kIte t e) (w := .boolean b) hpre.2.1, ?_,
                    ⟨frameTyped_kIte hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  · cases b
                    · exact framesWf_cons_intro
                        (f := ⟨e ++ stmts, env, eval', ret⟩)
                        (instrsWf_append_intro _ _
                          (instrWf_kIte_elim hpre.2.2.1.1.1).2 hpre.2.2.1.1.2)
                        hpre.2.2.1.2
                    · exact framesWf_cons_intro
                        (f := ⟨t ++ stmts, env, eval', ret⟩)
                        (instrsWf_append_intro _ _
                          (instrWf_kIte_elim hpre.2.2.1.1.1).1 hpre.2.2.1.1.2)
                        hpre.2.2.1.2
                  · rw [machineRet_head_swap]
                    exact hpre.2.2.2.2
              | undefined =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .undefined :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | null =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .null :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | number m =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .number m :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | str m =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .str m :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | obj m =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .obj m :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | listV m =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .listV m :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | descV m =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .descV m :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim
              | compl a b =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kIte t e :: stmts, env, .compl a b :: eval', ret⟩ := hpre.2.2.2.1.1
                  rw [frameTyped_kIte_reject_nonbool
                    (by intro b hb; exact JSValue.noConfusion hb)] at h1
                  exact h1.elim

/-- The kPop arm. -/
theorem SR_kPop (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η .kPop s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kPop :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kPop_reject_nil] at h1
              exact h1.elim
          | cons w eval' =>
              refine ⟨η, hpre.1, heapOk_drop_eval hpre.2.1,
                framesWf_cons_intro (f := ⟨stmts, env, eval', ret⟩)
                  hpre.2.2.1.1.2 hpre.2.2.1.2,
                ⟨frameTyped_kPop hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

/-- The kSet arm. -/
theorem SR_kSet (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kSet x) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kSet x :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kSet_reject_nil] at h1
              exact h1.elim
          | cons w eval' =>
              refine ⟨η, hpre.1, heapOk_push_env hpre.2.1,
                framesWf_cons_intro (f := ⟨stmts, (x, w) :: env, eval', ret⟩)
                  hpre.2.2.1.1.2 hpre.2.2.1.2,
                ⟨frameTyped_kSet hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

/-- The kEval-const arm (a pushing arm; all value shapes). -/
theorem SR_kEval_const (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (v : JSValue) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.const v)) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v' fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          refine ⟨η, hpre.1, ?_,
            framesWf_cons_intro (f := ⟨stmts, env, v :: eval, ret⟩)
              hpre.2.2.1.1.2 hpre.2.2.1.2,
            ⟨frameTyped_kEval_const hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          · exact heapOk_push_eval (i := .kEval (.const v))
              (fun l hl => hpre.2.2.1.1.1 l (by
                simp only [instrLocs, exprLocs]
                exact hl)) hpre.2.1
          · rw [machineRet_head_swap]
            exact hpre.2.2.2.2

theorem findAO_mem : ∀ {reg : AOReg} {n : «String»} {e : List «String» × Prog},
    findAO reg n = some e → (n, e) ∈ reg
  | [], _, _, h => by simp [findAO] at h
  | ⟨m, e'⟩ :: tl, n, e, h => by
      simp only [findAO] at h
      split at h
      · next hmn =>
          obtain rfl := Option.some.inj h
          rw [beq_iff_eq.mp hmn]
          exact List.mem_cons_self ..
      · next hmn =>
          exact List.mem_cons_of_mem _ (findAO_mem h)

theorem findAO_isSome {reg : AOReg} {n : «String»}
    (h : (findAO reg n).isSome = Bool.true) :
    ∃ e, findAO reg n = some e := by
  cases hf : findAO reg n with
  | none => rw [hf] at h; simp at h
  | some e => exact ⟨e, rfl⟩

theorem popArgs_elim {ps : List Ty} {σ : List Ty}
    (h : popArgs ps σ = Bool.true) :
    σ.length ≥ ps.length ∧ leTy (σ.take ps.length).reverse ps = Bool.true := by
  simp only [popArgs, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, h.2⟩

theorem sigParams_of_sigFind {sigs : SigTable} {f : «String»} {ps : List Ty}
    {retj : List Pending} (h : sigFind sigs f = some (ps, retj)) :
    sigParams sigs f = ps := by
  simp only [sigParams, h]

theorem sigCompls_of_sigFind {sigs : SigTable} {f : «String»} {ps : List Ty}
    {retj : List Pending} (h : sigFind sigs f = some (ps, retj)) :
    sigCompls sigs f = retj := by
  simp only [sigCompls, h]

/-- kCall: one successor world, the completion union pushed on the
    caller's stack. -/
theorem checkSeq_kCall {sigs : SigTable} {r : Ty} {W : World}
    {f : «String»} {n : Nat} {ps : List Ty} {retj : List Pending}
    {rest : List Instr}
    (hsig : sigFind sigs f = some (ps, retj))
    (har : ((ps.length == n) || (ps.length == n + 1)) = Bool.true)
    (hpop : popArgs (if ps.length == n then ps else ps.take n) W.σ
      = Bool.true) :
    checkSeq sigs r W (.kCall f n :: rest)
      = checkSeq sigs r { W with σ := complTy retj :: W.σ.drop n } rest := by
  simp only [checkSeq, step1, hsig, har, hpop, forkTC_cons]

/-- kCall inversion: an accepted call yields the signature, the arity
    hit, the argument check, and the post-call world's check. -/
theorem checkSeq_kCall_elim {sigs : SigTable} {r : Ty} {W : World}
    {f : «String»} {n : Nat} {rest : List Instr} {fb : Flows}
    (h : checkSeq sigs r W (.kCall f n :: rest) = TCResult.flows fb) :
    ∃ (ps : List Ty) (retj : List Pending),
      sigFind sigs f = some (ps, retj)
      ∧ ((ps.length == n) || (ps.length == n + 1)) = Bool.true
      ∧ popArgs (if ps.length == n then ps else ps.take n) W.σ = Bool.true
      ∧ checkSeq sigs r { W with σ := complTy retj :: W.σ.drop n } rest
          = TCResult.flows fb := by
  have hex : ∃ (ps : List Ty) (retj : List Pending),
      sigFind sigs f = some (ps, retj)
      ∧ ((ps.length == n) || (ps.length == n + 1)) = Bool.true
      ∧ popArgs (if ps.length == n then ps else ps.take n) W.σ = Bool.true := by
    cases hsig : sigFind sigs f with
    | none =>
        simp only [checkSeq, step1, hsig] at h
        exact absurd h (by simp)
    | some pr =>
        obtain ⟨ps, retj⟩ := pr
        cases har : ((ps.length == n) || (ps.length == n + 1)) with
        | false =>
            simp only [checkSeq, step1, hsig, har] at h
            exact absurd h (by simp)
        | true =>
            cases hpop : popArgs (if ps.length == n then ps else ps.take n) W.σ with
            | false =>
                simp only [checkSeq, step1, hsig, har, hpop] at h
                exact absurd h (by simp)
            | true => exact ⟨ps, retj, rfl, har, hpop⟩
  obtain ⟨ps, retj, hsig, har, hpop⟩ := hex
  refine ⟨ps, retj, hsig, har, hpop, ?_⟩
  simp only [checkSeq, step1, hsig, har, hpop, forkTC_cons] at h
  exact h

/-- popArgs bounds the argument-stack length (under the arity hit). -/
theorem popArgs_n_le {ps : List Ty} {σ : List Ty} {n : Nat}
    (har : ((ps.length == n) || (ps.length == n + 1)) = Bool.true)
    (hpop : popArgs (if ps.length == n then ps else ps.take n) σ = Bool.true) :
    n ≤ σ.length := by
  obtain ⟨hge, -⟩ := popArgs_elim hpop
  cases hn : (ps.length == n) with
  | true =>
      have hpn : ps.length = n := beq_iff_eq.mp hn
      have hif : (if (ps.length == n) = true then ps else ps.take n) = ps := by
        simp [hn]
      rw [hif] at hge
      omega
  | false =>
      have har2 : (ps.length == n + 1) = Bool.true := by
        rw [hn, Bool.false_or] at har
        exact har
      have hpn : ps.length = n + 1 := beq_iff_eq.mp har2
      have hif : (if (ps.length == n) = true then ps else ps.take n) = ps.take n := by
        simp [hn]
      rw [hif] at hge
      have hlen : (ps.take n).length = n := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      omega

/-- popArgs types the n popped arguments against the parameter prefix. -/
theorem popArgs_le_take {ps : List Ty} {σ : List Ty} {n : Nat}
    (har : ((ps.length == n) || (ps.length == n + 1)) = Bool.true)
    (hpop : popArgs (if ps.length == n then ps else ps.take n) σ = Bool.true) :
    leTy ((σ.take n).reverse) (ps.take n) = Bool.true := by
  obtain ⟨-, hle⟩ := popArgs_elim hpop
  cases hn : (ps.length == n) with
  | true =>
      have hpn : ps.length = n := beq_iff_eq.mp hn
      have hif : (if (ps.length == n) = true then ps else ps.take n) = ps := by
        simp [hn]
      rw [hif] at hle
      rw [show n = ps.length from hpn.symm, List.take_length]
      exact hle
  | false =>
      have har2 : (ps.length == n + 1) = Bool.true := by
        rw [hn, Bool.false_or] at har
        exact har
      have hpn : ps.length = n + 1 := beq_iff_eq.mp har2
      have hif : (if (ps.length == n) = true then ps else ps.take n) = ps.take n := by
        simp [hn]
      rw [hif] at hle
      have hlen : (ps.take n).length = n := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      rw [hlen] at hle
      exact hle

/-- The runtime argument typings meet the declared parameter prefix:
    from the checker's popArgs over the singleton abstraction. -/
theorem runtime_args_le {sigs : SigTable} {η : HeapCallableTy} {f : «String»}
    {n : Nat}
    {ps : List Ty} {retj : List Pending} {eval : List JSValue}
    (hsig : sigFind sigs f = some (ps, retj))
    (har : ((ps.length == n) || (ps.length == n + 1)) = Bool.true)
    (hpop : popArgs (if ps.length == n then ps else ps.take n)
      (eval.map (fun v => [normalizeAtom η (typeOfV v)])) = Bool.true) :
    ((eval.take n).reverse.map (fun v => [normalizeAtom η (typeOfV v)])).length
        ≤ (sigParams sigs f).length
      ∧ leTy ((eval.take n).reverse.map (fun v => [normalizeAtom η (typeOfV v)]))
          ((sigParams sigs f).take
            ((eval.take n).reverse.map (fun v => [normalizeAtom η (typeOfV v)])).length)
          = Bool.true := by
  have hnl : n ≤ eval.length := by
    simpa [List.length_map] using popArgs_n_le har hpop
  have htake_len : (eval.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left hnl]
  have hts : (eval.take n).reverse.map (fun v => [normalizeAtom η (typeOfV v)])
      = ((eval.map (fun v => [normalizeAtom η (typeOfV v)])).take n).reverse := by
    rw [List.map_reverse, List.map_take]
  have hlen_eq : ((eval.take n).reverse.map (fun v => [normalizeAtom η (typeOfV v)])).length = n := by
    rw [List.length_map, List.length_reverse, htake_len]
  have hpn : n ≤ ps.length := by
    cases h : (ps.length == n) with
    | true =>
        rw [beq_iff_eq.mp h]
        exact Nat.le_refl n
    | false =>
        rw [h, Bool.false_or] at har
        rw [beq_iff_eq.mp har]
        omega
  rw [sigParams_of_sigFind hsig]
  refine ⟨?_, ?_⟩
  · rw [hlen_eq]; exact hpn
  · rw [hlen_eq, hts]
    exact popArgs_le_take har hpop

/-- The certificate at the runtime argument typings: the callee frame
    checks. -/
theorem callee_frameChecks {sigs : SigTable} {reg : AOReg}
    {η : HeapCallableTy} {fname : «String»}
    {ps : List «String»} {body : Prog} {args : List JSValue}
    (hcert : registryCertified sigs reg)
    (hmem : (fname, (ps, body)) ∈ reg)
    (hlen : (args.reverse.map (fun v => [normalizeAtom η (typeOfV v)])).length
      ≤ (sigParams sigs fname).length)
    (hle : leTy (args.reverse.map (fun v => [normalizeAtom η (typeOfV v)]))
      ((sigParams sigs fname).take
        (args.reverse.map (fun v => [normalizeAtom η (typeOfV v)])).length) = Bool.true) :
    frameChecks sigs η ⟨compileSteps body, ps.zip args.reverse, [], fname⟩ := by
  obtain ⟨-, hc⟩ := hcert fname ps body hmem
  obtain ⟨fb, hchk, hterm, -⟩ :=
    certifies_flows_elim (hc η (args.reverse.map (fun v => [normalizeAtom η (typeOfV v)])) hlen hle)
  simp only [frameChecks, frameWorld, envTyOf_zipTy η, hchk, hterm, List.map_nil]

/-- The machine's registry-hit kCall step, spelled out. -/
theorem fstep_kCall_found {reg : AOReg} {fname : «String»}
    {ps : List «String»} {body : Prog} {n : Nat} {rest : List Instr}
    {env : Env} {eval : List JSValue} {heap : Heap} {nl : Nat} {fs : List Fr}
    {ret : «String»}
    (hfao : findAO reg fname = some (ps, body))
    (hlen : n ≤ eval.length) :
    fstep reg (.frames (⟨.kCall fname n :: rest, env, eval, ret⟩ :: fs) heap nl)
      = .frames (⟨compileSteps body, ps.zip (eval.take n).reverse, [], fname⟩
          :: ⟨rest, env, eval.drop n, ret⟩ :: fs) heap nl := by
  simp only [fstep]
  split
  · exfalso; omega
  · simp only [hfao]

theorem machineRet_cons_congr {sigs : SigTable} {f g : Fr} {fs : List Fr}
    (h : f.ret = g.ret) : machineRet sigs (f :: fs) = machineRet sigs (g :: fs) := by
  cases fs with
  | nil => simp [machineRet, h]
  | cons x xs => simp [machineRet, List.getLast?_cons_cons]

/-- frameChecks unpacked. -/
theorem frameChecks_elim {sigs : SigTable} {η : HeapCallableTy} {f : Fr}
    (h : frameChecks sigs η f) :
    ∃ fb, checkSeq sigs (sigRetTy sigs f.ret) (frameWorld η f) f.stmts
        = TCResult.flows fb ∧ partialTerminal fb = Bool.true := by
  cases hc : checkSeq sigs (sigRetTy sigs f.ret) (frameWorld η f) f.stmts with
  | flows fb =>
      exact ⟨fb, rfl, by rw [frameChecks, hc] at h; exact h⟩
  | reject s w =>
      rw [frameChecks, hc] at h
      exact h.elim

theorem frameOkUnder_elim {sigs : SigTable} {η : HeapCallableTy} {n : «String»}
    {f : Fr}
    (h : frameOkUnder sigs η n f) :
    ∃ fb, checkSeq sigs (sigRetTy sigs f.ret)
      { η := η, Γ := envTyOf η f.env, σ := complTy (sigCompls sigs n)
            :: f.eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
      f.stmts = TCResult.flows fb ∧ partialTerminal fb = Bool.true := by
  cases hch : checkSeq sigs (sigRetTy sigs f.ret)
      { η := η, Γ := envTyOf η f.env, σ := complTy (sigCompls sigs n)
            :: f.eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
      f.stmts with
  | flows fb => exact ⟨fb, rfl, by rw [frameOkUnder, hch] at h; exact h⟩
  | reject s w => rw [frameOkUnder, hch] at h; exact h.elim

/-- THE kCall ARM (registry-hit; the native branch is the
    specialization capstone's business). -/
theorem SR_kCall (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (fname : «String») (n : Nat) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kCall fname n) s r := by
  intro hcert hcover _ hpre
  have hclosed : ∀ (m : «String») (ps : List Ty) (retj : List Pending),
      sigFind sigs m = some (ps, retj) → (findAO reg m).isSome = Bool.true :=
    hcover.1
  cases s with
  | fdone v fs heap nl n' => exact ⟨η, hpre⟩
  | fell fs heap nl n' => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          obtain ⟨fb, hchk, hterm⟩ := frameChecks_elim hpre.2.2.2.1.1
          simp only [frameWorld] at hchk
          obtain ⟨ps, retj, hsig, har, hpop, hpost⟩ := checkSeq_kCall_elim hchk
          dsimp only at hpost
          have hlen : n ≤ eval.length := by
            simpa [List.length_map] using popArgs_n_le har hpop
          obtain ⟨⟨psr, body⟩, hfao⟩ :=
            findAO_isSome (hclosed fname ps retj hsig)
          have hregmem : (fname, (psr, body)) ∈ reg := findAO_mem hfao
          obtain ⟨hlen', hle'⟩ := runtime_args_le hsig har hpop
          have hcl := callee_frameChecks hcert hregmem hlen' hle'
          have hcaller : frameOkUnder sigs η fname ⟨stmts, env, eval.drop n, ret⟩ := by
            simp only [frameOkUnder, sigCompls_of_sigFind hsig]
            rw [List.map_drop, hpost]
            exact hterm
          rw [fstep_kCall_found hfao hlen]
          refine ⟨η, hpre.1, ⟨?_, ?_, hpre.2.1.2⟩, ⟨?_, ?_, hpre.2.2.1.2⟩,
            ⟨hcl, hcaller, hpre.2.2.2.1.2⟩, ?_⟩
          · intro l hl
            simp only [List.flatMap_nil, List.append_nil] at hl
            obtain ⟨v, hv, hpl⟩ := List.mem_flatMap.mp hl
            obtain ⟨pair, hpmem, rfl⟩ := List.mem_map.mp hv
            have hvm : (Prod.snd pair) ∈ (eval.take n).reverse :=
              zip_snd_mem _ _ hpmem
            exact hpre.2.1.1 l (List.mem_append.mpr (Or.inl
              (List.mem_flatMap.mpr
                ⟨_, List.mem_of_mem_take (List.mem_reverse.mp hvm), hpl⟩)))
          · intro l hl
            have h1 : l ∈ ((eval.drop n).flatMap locsOf
                ++ List.flatMap locsOf (List.map Prod.snd env)) := hl
            rcases List.mem_append.mp h1 with h1 | h1
            · exact hpre.2.1.1 l (List.mem_append.mpr
                (Or.inl (mem_flatMap_of_mem_drop h1)))
            · exact hpre.2.1.1 l (List.mem_append.mpr (Or.inr h1))
          · show instrsWf heap nl (compileSteps body)
            exact (hcert fname psr body hregmem).1 heap nl
          · exact hpre.2.2.1.1.2
          · rw [machineRet_cons_cons,
              machineRet_cons_congr (f := ⟨stmts, env, eval.drop n, ret⟩)
                (g := ⟨.kCall fname n :: stmts, env, eval, ret⟩) rfl]
            exact hpre.2.2.2.2

/- ## The kCall arm (registry hit)

    Post = callee :: callerPost :: fs' and the obligations map onto
    the machinery just before:
    1. callee frameChecks = certifies sigs fname ps' ts body at
       ts := (eval.take n).reverse.map singleton — leTy ts params
       from the checker's popArgs (popArgs_le_take + map_take /
       map_reverse); Γ = envTyOf (ps'.zip …) = zipTy ps' ts
       (envTyOf_zipTy). The certificate premise is the PREFIX form —
       kCall accepts an (n+1)-parameter callee at n arguments, so the
       typing only reaches a prefix of the declared params.
    2. callerPost frameOkUnder fname — verbatim the checker's kCall
       arm (checkSeq_kCall_elim): the post world
       complTy (sigCompls fname) :: σ.drop n matches under
       List.map_drop.
    3. machineRet — machineRet_cons_cons + machineRet_cons_congr.
    4. Vacuous arms: underflow is impossible (popArgs_n_le), unknown
       callee rejects (sigFind none), and reg-miss names are excluded
       by the hclosed premise below. hclosed is EXACTLY the native
       dispatch gap: the machine answers Get/Call/… natively while
       the registry does not, pushing a singleton completion that
       must be refined into the checker's union — the specialization
       capstone. -/

/- ## Proof layer XX: the specialization capstone — helper layer

    Refinement direction: w' ≤ w (w' is the RUNTIME world, w the
    CERTIFICATE world). A coarse successful check must stay
    successful at the refined world, and its falling worlds must
    cover the refined falling worlds (loop joins need the coverage
    to re-establish neutrality on the refined falls). This layer
    proves the split covariances and the loop join; the full
    56-arm induction (checkSeq_specialize) is the remaining step. -/

/-- Result specialization: coarse `flows` forces refined `flows` and
    refined falls refine coarse falls; a coarse reject is vacuous. -/
def specLe (res' res : TCResult) : Prop :=
  match res with
  | .flows fb =>
      match res' with
      | .flows fb' => ∀ v ∈ fb'.falls, ∃ u ∈ fb.falls, worldLe v u
      | .reject _ _ => False
  | .reject _ _ => True

/- ## The relaxed layer: unbound IS a type (the bottom).

    The loop-iteration's per-round invariant (the user's induction)
    is the SUBSET relation, not the full envLe: the refined can
    transiently lack a binding the coarse has (the branch that
    binds it was refined away), recovering at stabilization. The
    relaxed specLe/worldLe below make the covariance carry the
    refined's extra REJECTS — a reject is a correct more-precise
    verdict (the machine from the refined world is stuck), not a
    coverage failure. -/

/-- The relaxed envLe: the one-directional refinement with unbound
    as the bottom type (defined here so both layers agree). -/
def envLeR (Γ' Γ : TyEnv) : Prop :=
  ∀ (x : «String»), ∀ t' ∈ tyLookup Γ' x,
    ∃ t ∈ tyLookup Γ x, tyLe t' t

theorem envLe_envLeR {Γ' Γ : TyEnv} (hle : envLe Γ' Γ) : envLeR Γ' Γ :=
  fun x t' ht' => hle.2.1 x t' ht'

/-- The relaxed specLe: the refined's verdict is flows-with-covered-
    falls OR the refined rejects (correctly: its world admits fewer
    behaviors — the machine from it is stuck). -/
def specLeR (res' res : TCResult) : Prop :=
  match res with
  | .flows _ => (∃ s w, res' = TCResult.reject s w) ∨ specLe res' res
  | .reject _ _ => True

theorem specLe_specLeR {res' res : TCResult} (h : specLe res' res) :
    specLeR res' res := by
  cases res' with
  | flows f => cases res with
    | flows f2 => exact Or.inr h
    | reject s w => exact True.intro
  | reject s w => cases res with
    | flows f2 => exact Or.inl ⟨s, w, rfl⟩
    | reject s2 w2 => exact True.intro

theorem specLeR_flows {res' : TCResult} {fb : Flows}
    (hrej : ∃ s w, res' = TCResult.reject s w) :
    specLeR res' (TCResult.flows fb) := Or.inl hrej

/-- A flows-refined specLeR carries the full specLe. -/
theorem specLeR_flows_left {a' : TCResult} {fa : Flows}
    (h : specLeR a' (TCResult.flows fa)) (hfl : ∃ f, a' = TCResult.flows f) :
    specLe a' (TCResult.flows fa) := by
  cases h with
  | inl hrej =>
      obtain ⟨s, w, hs⟩ := hrej
      obtain ⟨f, hf⟩ := hfl
      rw [hf] at hs
      exact TCResult.noConfusion hs
  | inr h => exact h

theorem specLeR_merge {a' a b' b : TCResult}
    (ha : specLeR a' a) (hb : specLeR b' b) :
    specLeR (mergeTC a' b') (mergeTC a b) := by
  cases a with
  | reject s w => exact trivial
  | flows fa =>
      cases b with
      | reject s w => exact trivial
      | flows fb =>
          cases a' with
          | flows fa' =>
              cases b' with
              | flows fb' =>
                  have haa : specLe (TCResult.flows fa') (TCResult.flows fa) :=
                    specLeR_flows_left ha ⟨fa', rfl⟩
                  have hbb : specLe (TCResult.flows fb') (TCResult.flows fb) :=
                    specLeR_flows_left hb ⟨fb', rfl⟩
                  refine Or.inr ?_
                  simp only [mergeTC]
                  intro v hv
                  rcases List.mem_append.mp hv with hv | hv
                  · obtain ⟨u, hu, hle⟩ := haa v hv
                    exact ⟨u, List.mem_append.mpr (Or.inl hu), hle⟩
                  · obtain ⟨u, hu, hle⟩ := hbb v hv
                    exact ⟨u, List.mem_append.mpr (Or.inr hu), hle⟩
              | reject s w => exact specLeR_flows ⟨s, w, by simp [mergeTC]⟩
          | reject s w => exact specLeR_flows ⟨s, w, by
              cases b' with
              | flows fb' => simp [mergeTC]
              | reject s2 w2 => simp [mergeTC]⟩

/-- The relaxed worldLe: the envLe side replaced by the one-directional
    refinement (unbound = the bottom type). -/
def worldLeR (w' w : World) : Prop :=
  w'.η = w.η ∧ envLeR w'.Γ w.Γ ∧ stackLe w'.σ w.σ
    ∧ envCov w'.η w'.Γ w.Γ ∧ stackCov w'.η w'.σ w.σ

theorem worldLe_worldLeR {w' w : World} (h : worldLe w' w) :
    worldLeR w' w :=
  ⟨h.1, envLe_envLeR h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem specLe_flows_elim {res' : TCResult} {fb : Flows}
    (h : specLe res' (TCResult.flows fb)) :
    ∃ fb', res' = TCResult.flows fb' ∧
      ∀ v ∈ fb'.falls, ∃ u ∈ fb.falls, worldLe v u := by
  cases res' with
  | flows fb' => exact ⟨fb', rfl, h⟩
  | reject s w => exact h.elim

theorem specLe_flows_intro {fb' fb : Flows}
    (h : ∀ v ∈ fb'.falls, ∃ u ∈ fb.falls, worldLe v u) :
    specLe (TCResult.flows fb') (TCResult.flows fb) := h

theorem specLe_reject (res' : TCResult) {s : Instr} {why : «String»} :
    specLe res' (TCResult.reject s why) := trivial

theorem specLe_merge {a' a b' b : TCResult}
    (ha : specLe a' a) (hb : specLe b' b) :
    specLe (mergeTC a' b') (mergeTC a b) := by
  cases a with
  | reject s w => exact trivial
  | flows fa =>
      cases b with
      | reject s w => exact trivial
      | flows fb =>
          obtain ⟨fa', rfl, hca⟩ := specLe_flows_elim ha
          obtain ⟨fb', rfl, hcb⟩ := specLe_flows_elim hb
          simp only [mergeTC, specLe]
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨u, hu, hle⟩ := hca v hv
            exact ⟨u, List.mem_append_left _ hu, hle⟩
          · obtain ⟨u, hu, hle⟩ := hcb v hv
            exact ⟨u, List.mem_append_right _ hu, hle⟩

theorem specLe_merge_left {x y z : TCResult} (h : specLe x z) :
    specLe x (mergeTC y z) := by
  cases y with
  | reject s w => exact trivial
  | flows fy =>
      cases z with
      | reject s w => exact trivial
      | flows fz =>
          obtain ⟨fx, rfl, hc⟩ := specLe_flows_elim h
          simp only [mergeTC, specLe]
          intro v hv
          obtain ⟨u, hu, hle⟩ := hc v hv
          exact ⟨u, List.mem_append_right _ hu, hle⟩

theorem specLe_merge_right {x y z : TCResult} (h : specLe x y) :
    specLe x (mergeTC y z) := by
  cases y with
  | reject s w => exact trivial
  | flows fy =>
      cases z with
      | reject s w => exact trivial
      | flows fz =>
          obtain ⟨fx, rfl, hc⟩ := specLe_flows_elim h
          simp only [mergeTC, specLe]
          intro v hv
          obtain ⟨u, hu, hle⟩ := hc v hv
          exact ⟨u, List.mem_append_left _ hu, hle⟩

/-- Fold of flows components is flows. -/
theorem fold_flows_exists {α : Type} {J : α → TCResult} :
    ∀ (ts : List α) (acc : TCResult), (∃ fa, acc = TCResult.flows fa) →
      (∀ a ∈ ts, ∃ f, J a = TCResult.flows f) →
      ∃ fr, ts.foldl (fun x a => mergeTC x (J a)) acc = TCResult.flows fr := by
  intro ts
  induction ts with
  | nil =>
      intro acc hacc _
      exact ⟨_, by rw [List.foldl_nil]; exact hacc.choose_spec⟩
  | cons a as ih =>
      intro acc hacc hall
      obtain ⟨fa, hfa⟩ := hall a (List.mem_cons_self ..)
      obtain ⟨fa0, hfa0⟩ := hacc
      have hm : ∃ f, mergeTC acc (J a) = TCResult.flows f := by
        refine ⟨⟨fa0.exits || fa.exits, fa0.throws || fa.throws,
          fa0.falls ++ fa.falls, fa0.diverges || fa.diverges,
          fa0.assumes ++ fa.assumes⟩, ?_⟩
        rw [hfa0, hfa]
        rfl
      obtain ⟨fr, hfr⟩ := ih (mergeTC acc (J a)) hm
        (fun b hb => hall b (List.mem_cons_of_mem _ hb))
      exact ⟨fr, by rw [List.foldl_cons]; exact hfr⟩

/-- Fold over noFlows: components are flows and the falls concat. -/
theorem fold_noFlows_falls {α : Type} {J : α → TCResult} :
    ∀ (ts : List α) (fb : Flows),
      ts.foldl (fun x a => mergeTC x (J a)) noFlows = TCResult.flows fb →
      (∀ a ∈ ts, ∃ f, J a = TCResult.flows f)
      ∧ fb.falls = ts.flatMap (fun a => fallsT (J a)) := by
  intro ts fb h
  have hnr : ∀ s w, ts.foldl (fun x a => mergeTC x (J a)) noFlows
      ≠ TCResult.reject s w := ne_reject_of_flows h
  obtain ⟨hcomp, heq⟩ := fold_merge_flows J ts noFlows hnr
  refine ⟨hcomp, ?_⟩
  have hfall : fb.falls = fallsT noFlows ++ ts.flatMap (fun a => fallsT (J a)) := by
    have hres := h.symm.trans heq
    exact congrArg Flows.falls (TCResult.flows.inj hres)
  rw [hfall]
  rfl

/-- Fold specialization: mate-covering index lists + pointwise specLe. -/
theorem fold_specLe {α β : Type} {J : α → TCResult} {J' : β → TCResult}
    {R : β → α → Prop} :
    ∀ (ws : List α) (ws' : List β) (fr : Flows),
      (∀ b ∈ ws', ∃ a ∈ ws, R b a) →
      (∀ b a, R b a → specLe (J' b) (J a)) →
      ws.foldl (fun x a => mergeTC x (J a)) noFlows = TCResult.flows fr →
      ∃ fr', ws'.foldl (fun x b => mergeTC x (J' b)) noFlows = TCResult.flows fr'
        ∧ ∀ v ∈ fr'.falls, ∃ u ∈ fr.falls, worldLe v u := by
  intro ws ws' fr hmate hpoint hcoarse
  obtain ⟨hccomp, hcfalls⟩ := fold_noFlows_falls ws fr hcoarse
  have hcomp' : ∀ b ∈ ws', ∃ f, J' b = TCResult.flows f := by
    intro b hb
    obtain ⟨a, ha, hR⟩ := hmate b hb
    obtain ⟨fa, hfa⟩ := hccomp a ha
    have hpb := hpoint b a hR
    rw [hfa] at hpb
    obtain ⟨fb', hfb', -⟩ := specLe_flows_elim hpb
    exact ⟨fb', hfb'⟩
  obtain ⟨fr', hfr'⟩ := fold_flows_exists ws' noFlows ⟨_, rfl⟩ hcomp'
  have hcfalls' := (fold_noFlows_falls ws' fr' hfr').2
  refine ⟨fr', hfr', ?_⟩
  intro v hv
  rw [hcfalls'] at hv
  obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.mp hv
  obtain ⟨a, ha, hR⟩ := hmate b hb
  obtain ⟨fa, hfa⟩ := hccomp a ha
  have hpb := hpoint b a hR
  rw [hfa] at hpb
  obtain ⟨fb', hfb', hcov⟩ := specLe_flows_elim hpb
  have hvb' : v ∈ fb'.falls := by
    rw [hfb'] at hvb
    exact hvb
  obtain ⟨u, hu, hle⟩ := hcov v hvb'
  refine ⟨u, ?_, hle⟩
  rw [hcfalls]
  exact List.mem_flatMap.mpr ⟨a, ha, by rw [hfa]; exact hu⟩

/-- Refinement gives the length and tmoves of zip with any fixed list. -/
theorem zip_tmoves_cov : ∀ {s' s : List Ty} {T : List Ty}, stackLe s' s →
    (List.zip s T).all (fun p => tmoves p.1 p.2) = Bool.true →
    (List.zip s' T).all (fun p => tmoves p.1 p.2) = Bool.true
  | [], [], T, _, h => h
  | [], _ :: _, T, h, _ => by cases h
  | _ :: _, [], T, h, _ => by cases h
  | a' :: s', a :: s, T, h, hz => by
      obtain ⟨hslot, hrest⟩ := stackLe_cons h
      cases T with
      | nil => rfl
      | cons u T' =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz ⊢
          exact ⟨tmoves_trans hslot.1 hz.1, zip_tmoves_cov hrest hz.2⟩

theorem neutral_transfer {σ₀ : List Ty} {u v : World} (hle : worldLe v u)
    (h : (u.σ.length == σ₀.length)
      && (List.zip u.σ σ₀).all (fun p => tmoves p.1 p.2) = Bool.true) :
    (v.σ.length == σ₀.length)
      && (List.zip v.σ σ₀).all (fun p => tmoves p.1 p.2) = Bool.true := by
  simp only [Bool.and_eq_true] at h ⊢
  have hlen : v.σ.length = u.σ.length := stackLe_length hle.2.2.1
  exact ⟨by rw [hlen]; exact h.1, zip_tmoves_cov hle.2.2.1 h.2⟩

/-- Refined split1 outputs are covered by coarse split1 outputs. -/
theorem split1_cov {x : «String»} {T : Ty} {w' w : World} {v' : World}
    (h : worldLe w' w) (hv' : v' ∈ split1 x T w') :
    ∃ v ∈ split1 x T w, worldLe v' v := by
  obtain ⟨hη, hΓ, hσ, hcovΓ, hcovσ⟩ := h
  cases hl' : tyLookup w'.Γ x with
  | none => rw [split1, hl'] at hv'; cases hv'
  | some S' =>
      cases hl : tyLookup w.Γ x with
      | none =>
          have hsome := hΓ.1 x
          rw [hl', hl] at hsome
          exact absurd hsome (by simp)
      | some S =>
          have hcovA : ∀ a' ∈ S', ∃ a ∈ S, atomCov w'.η a' a := by
            intro a' ha'
            obtain ⟨t, ht, htc⟩ := hcovΓ x S' (by rw [hl'])
            rw [hl] at ht
            have hSe : t = S := by simpa using ht.symm
            rw [hSe] at htc
            exact htc a' ha'
          have hcov : ∀ a' ∈ S', ∃ a ∈ S, tmovesV a' a = Bool.true := by
            intro a' ha'
            obtain ⟨a, ha, hac⟩ := hcovA a' ha'
            exact ⟨a, ha, atomCov_tmoves hac⟩
          have hmeetle : tyLe (meetTy S' T) (meetTy S T) :=
            tyLe_of_atom_cov (fun a' ha' => meetTy_cov hcov a' ha')
          have hremle : tyLe (removeTy S' T) (removeTy S T) :=
            tyLe_of_atom_cov (fun a' ha' => removeTy_cov hcov a' ha')
          have hmeetcov : tyCov w'.η (meetTy S' T) (meetTy S T) :=
            meetTy_tyCov hcovA
          have hremcov : tyCov w'.η (removeTy S' T) (removeTy S T) :=
            removeTy_tyCov hcovA
          rw [split1, hl'] at hv'
          rw [split1, hl]
          simp only [List.mem_append] at hv' ⊢
          rcases hv' with hv' | hv'
          · cases hm' : meetTy S' T with
            | nil => rw [hm'] at hv'; cases hv'
            | cons m' ms' =>
                rw [hm'] at hv'
                simp only [List.mem_singleton] at hv'
                subst hv'
                have hm'mem : m' ∈ meetTy S' T := by rw [hm']; exact List.mem_cons_self ..
                obtain ⟨m, hm_mem, -⟩ := meetTy_cov hcov m' hm'mem
                have hne : meetTy S T ≠ [] := by
                  intro hnil; rw [hnil] at hm_mem; cases hm_mem
                refine ⟨{ w with Γ := (x, meetTy S T) :: w.Γ, σ := [.isValue (.boolean Bool.true)] :: w.σ }, ?_, ?_⟩
                · left
                  cases hm : meetTy S T with
                  | nil => exact absurd hm hne
                  | cons m ms => simp
                · exact ⟨hη, envLe_cons hΓ ⟨hm' ▸ hmeetle,
                    fun _ => List.cons_ne_nil _ _⟩,
                    ⟨⟨tmoves_refl _, fun h => h⟩, hσ⟩,
                    envCov_cons hcovΓ (by rw [← hm']; exact hmeetcov),
                    stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
          · cases hm' : removeTy S' T with
            | nil => rw [hm'] at hv'; cases hv'
            | cons m' ms' =>
                rw [hm'] at hv'
                simp only [List.mem_singleton] at hv'
                subst hv'
                have hm'mem : m' ∈ removeTy S' T := by rw [hm']; exact List.mem_cons_self ..
                obtain ⟨m, hm_mem, -⟩ := removeTy_cov hcov m' hm'mem
                have hne : removeTy S T ≠ [] := by
                  intro hnil; rw [hnil] at hm_mem; cases hm_mem
                refine ⟨{ w with Γ := (x, removeTy S T) :: w.Γ, σ := [.isValue (.boolean Bool.false)] :: w.σ }, ?_, ?_⟩
                · right
                  cases hm : removeTy S T with
                  | nil => exact absurd hm hne
                  | cons m ms => simp
                · exact ⟨hη, envLe_cons hΓ ⟨hm' ▸ hremle,
                    fun _ => List.cons_ne_nil _ _⟩,
                    ⟨⟨tmoves_refl _, fun h => h⟩, hσ⟩,
                    envCov_cons hcovΓ (by rw [← hm']; exact hremcov),
                    stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
/-- Agreement for a total Bool split decider: covered atoms must
    receive the same verdict. -/
def DecAgree (η : HeapCallableTy) (dec : VTy → Bool) : Prop :=
  ∀ {a' a : VTy}, atomCov η a' a → dec a' = dec a

theorem splitP1_cov {x : «String»} {dec : VTy → Bool} {w' w : World}
    {v' : World} (hdec : DecAgree w.η dec) (h : worldLe w' w)
    (hv' : v' ∈ splitP1 x dec w') :
    ∃ v ∈ splitP1 x dec w, worldLe v' v := by
  obtain ⟨hη, hΓ, hσ, hcovΓ, hcovσ⟩ := h
  rw [← hη] at hdec
  cases hl' : tyLookup w'.Γ x with
  | none => rw [splitP1, hl'] at hv'; cases hv'
  | some S' =>
      cases hl : tyLookup w.Γ x with
      | none =>
          have hsome := hΓ.1 x
          rw [hl', hl] at hsome
          exact absurd hsome (by simp)
      | some S =>
          have hcovA : ∀ a' ∈ S', ∃ a ∈ S, atomCov w'.η a' a := by
            intro a' ha'
            obtain ⟨t, ht, htc⟩ := hcovΓ x S' (by rw [hl'])
            rw [hl] at ht
            have hSe : t = S := by simpa using ht.symm
            rw [hSe] at htc
            exact htc a' ha'
          have mk_le : ∀ {a' a : VTy} (hac : atomCov w'.η a' a)
              (hdd : dec a' = dec a),
              worldLe
                { w' with Γ := (x, [a']) :: w'.Γ, σ := [.isValue (.boolean (dec a'))] :: w'.σ }
                { w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean (dec a))] :: w.σ } := by
            intro a' a hac hdd
            rw [hdd]
            exact ⟨hη, envLe_cons hΓ
              ⟨by simp [tyLe, tmoves, atomCov_tmoves hac],
                fun _ => List.cons_ne_nil _ _⟩,
              ⟨⟨tmoves_refl _, fun h => h⟩, hσ⟩,
              envCov_cons hcovΓ (atomCov_single hac),
              stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
          simp only [splitP1, hl', List.mem_flatMap] at hv'
          obtain ⟨a', ha', hv'a'⟩ := hv'
          obtain ⟨a, ha, hac⟩ := hcovA a' ha'
          have hdd : dec a' = dec a := hdec hac
          simp only [splitP1, hl, List.mem_flatMap, splitP1At,
            List.mem_singleton] at hv'a' ⊢
          subst hv'a'
          refine ⟨{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean (dec a))] :: w.σ },
            ⟨a, ha, rfl⟩, ?_⟩
          exact mk_le hac hdd

theorem DecAgree_predDecide {η : HeapCallableTy} {f : «String»}
    {dec : VTy → Bool} (hd : predDecide η f = some dec) :
    DecAgree η dec :=
  fun hac => atomCov_dec hac f dec hd

/-- Verdict adjustment (b-adapted splits) preserves agreement. -/
theorem DecAgree_beq {dec : VTy → Bool} {η : HeapCallableTy} {b : Bool}
    (h : DecAgree η dec) : DecAgree η (fun a => dec a == b) :=
  fun hac => by dsimp only; rw [h hac]

/-- The completion-kind deciders are total and cover-stable. -/
theorem DecAgree_primDecide {η : HeapCallableTy} {p : Prim} {dec : VTy → Bool}
    (hd : primDecide p = some dec) : DecAgree η dec := by
  intro a' a hac
  have hle := atomCov_tmoves hac
  cases p <;> simp only [primDecide] at hd
  all_goals first
    | (injection hd with hdec
       subst hdec
       cases a' <;> cases a <;> simp_all [tmovesV])
    | cases hd

theorem specLe_loop_join {fb' fb : Flows} {k' k : TCResult}
    (h : specLe k' k) :
    specLe
      (match k' with
       | .flows fr' => .flows { exits := fb'.exits || fr'.exits, throws := fb'.throws || fr'.throws, falls := fr'.falls, assumes := fb'.assumes ++ fr'.assumes }
       | res => res)
      (match k with
       | .flows fr => .flows { exits := fb.exits || fr.exits, throws := fb.throws || fr.throws, falls := fr.falls, assumes := fb.assumes ++ fr.assumes }
       | res => res) := by
  cases k with
  | reject s w => trivial
  | flows fr =>
      obtain ⟨fr', rfl, hcov⟩ := specLe_flows_elim h
      exact hcov

theorem checkLoopBody_spec (site : Instr) (σ₀ : List Ty) (k : Worlds → TCResult)
    {rbody' rbody : TCResult}
    (hspec : specLe rbody' rbody)
    (hk : ∀ fs' fs, (∀ v ∈ fs', ∃ u ∈ fs, worldLe v u) → specLe (k fs') (k fs)) :
    specLe (checkLoopBody rbody' site σ₀ k) (checkLoopBody rbody site σ₀ k) := by
  cases rbody with
  | reject s w => exact trivial
  | flows fb =>
      obtain ⟨fb', rfl, hcov⟩ := specLe_flows_elim hspec
      simp only [checkLoopBody]
      by_cases hneu : fb.falls.all (fun w =>
        w.σ.length == σ₀.length
          && (List.zip w.σ σ₀).all (fun (t, u) => tmoves t u)) = true
      · have hneu' : fb'.falls.all (fun w =>
            w.σ.length == σ₀.length
              && (List.zip w.σ σ₀).all (fun (t, u) => tmoves t u)) = true := by
          rw [List.all_eq_true] at hneu ⊢
          intro v hv
          obtain ⟨u, hu, hle⟩ := hcov v hv
          exact neutral_transfer hle (hneu u hu)
        cases hkr : k fb.falls with
        | reject s w =>
            simp only [hneu]
            exact trivial
        | flows fr =>
            have hspec' : specLe (k fb'.falls) (TCResult.flows fr) := by
              rw [← hkr]; exact hk _ _ hcov
            obtain ⟨fr', hfr', hcov'⟩ := specLe_flows_elim hspec'
            simp only [hneu, hneu', hfr']
            exact hcov' 
      · simp only [hneu]
        exact trivial

/- ## Proof layer XXI: fork nonempty-preservation and the fork lift -/

/-- A bare atom that a refined atom reaches MEETS it (the only
    move-without-meet pairs are complN/complT, which are not bare). -/
theorem meetAtom_some_of_tmovesV_bare {a' a : VTy}
    (h : tmovesV a' a = Bool.true) (hb : isBareVTy a = Bool.true) :
    ∃ m, meetAtom a' a = some m := by
  cases a with
  | complN p => simp [isBareVTy] at hb
  | complT => simp [isBareVTy] at hb
  | anyValue c =>
      cases c <;> cases a' <;>
        simp_all [tmovesV, meetAtom, decide_eq_true_eq, beq_iff_eq]
  | isValue v =>
      cases a' <;> simp_all [tmovesV, meetAtom, beq_iff_eq]
  | desc fs =>
      cases a' <;> simp_all [tmovesV, meetAtom, decide_eq_true_eq]
  | notPresent =>
      cases a' <;> simp_all [tmovesV, meetAtom]

/-- Every atom either meets a BARE T or survives the difference. -/
theorem atom_split_nonempty {a' : VTy} {T : Ty}
    (hbare : ∀ b ∈ T, isBareVTy b = Bool.true) :
    (∃ b ∈ T, ∃ m, meetAtom a' b = some m) ∨ removeAtom a' T ≠ [] := by
  by_cases hmeet : ∃ b ∈ T, ∃ m, meetAtom a' b = some m
  · exact Or.inl hmeet
  · right
    have hmoves : T.any (fun b => tmovesV a' b) = Bool.false := by
      cases h : T.any (fun b => tmovesV a' b) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨b, hb, hvb⟩ := List.any_eq_true.mp h
          obtain ⟨m, hmm⟩ := meetAtom_some_of_tmovesV_bare hvb (hbare b hb)
          exact hmeet ⟨b, hb, m, hmm⟩
    rw [removeAtom, hmoves]
    cases hbc : isBoolClass a' with
    | false => simp [hbc]
    | true =>
        have ha' : a' = .anyValue .bool := isBoolClass_inv hbc
        subst ha'
        have hnoT : ∀ (b : Bool), T.any (isBoolSing b) = Bool.true → False := by
          intro b hb
          exfalso
          obtain ⟨c, hc, hbc2⟩ := List.any_eq_true.mp hb
          have hcv : c = .isValue (.boolean b) := isBoolSing_inv hbc2
          exact hmeet ⟨c, hc, .isValue (.boolean b), by
            rw [hcv]; cases b <;> simp [meetAtom, tagOf]⟩
        cases h1 : T.any (isBoolSing Bool.true) with
        | true => exact absurd h1 (hnoT Bool.true)
        | false =>
            cases h2 : T.any (isBoolSing Bool.false) with
            | true => exact absurd h2 (hnoT Bool.false)
            | false => simp [hbc, h1, h2]

/-- For BARE T, a nonempty refined slot splits nonempty. -/
theorem split1_ne_of_bare {x : «String»} {T : Ty} {w : World} {S' : Ty}
    (hbare : ∀ b ∈ T, isBareVTy b = Bool.true)
    (hl : tyLookup w.Γ x = some S') (hne : S' ≠ []) :
    split1 x T w ≠ [] := by
  obtain ⟨a', ha'⟩ := List.exists_mem_of_ne_nil S' hne
  have hcase := atom_split_nonempty (a' := a') (T := T) hbare
  rw [split1, hl]
  cases hm : meetTy S' T with
  | cons m ms => simp [hm]
  | nil =>
      rcases hcase with ⟨b, hb, m, hmm⟩ | hrem
      · exfalso
        have hmem : m ∈ meetTy S' T := by
          simp only [meetTy]
          exact List.mem_flatMap.mpr ⟨a', ha',
            List.mem_flatMap.mpr ⟨b, hb, by simp [hmm]⟩⟩
        rw [hm] at hmem
        cases hmem
      · have hremTy : removeTy S' T ≠ [] := by
          obtain ⟨m0, hm0⟩ := List.exists_mem_of_ne_nil _ hrem
          intro hnil
          have hmem : m0 ∈ removeTy S' T :=
            List.mem_flatMap.mpr ⟨a', ha', hm0⟩
          rw [hnil] at hmem
          cases hmem
        cases hr : removeTy S' T with
        | nil => exact absurd hr hremTy
        | cons m ms => simp [hm, hr]

/-- Coarse nonempty split1 (BARE test type) stays nonempty refined. -/
theorem split1_ne_of_worldLe {x : «String»} {T : Ty} {w' w : World}
    (hbare : ∀ b ∈ T, isBareVTy b = Bool.true) (h : worldLe w' w)
    (hne : split1 x T w ≠ []) : split1 x T w' ≠ [] := by
  obtain ⟨-, hΓ, -, -, -⟩ := h
  cases hl : tyLookup w.Γ x with
  | none => rw [split1, hl] at hne; exact absurd rfl hne
  | some S =>
      have hSne : S ≠ [] := by
        intro hS
        subst hS
        apply hne
        simp [split1, hl, meetTy, removeTy]
      obtain ⟨S', ht', hS'ne, -⟩ := hΓ.2.2 x S (by rw [hl]; simp) hSne
      have hl' : tyLookup w'.Γ x = some S' := by
        cases hlook : tyLookup w'.Γ x with
        | none => rw [hlook] at ht'; cases ht'
        | some U => rw [hlook] at ht'; simp_all
      exact split1_ne_of_bare hbare hl' hS'ne

/-- Coverage for the undecided-predicate fork: an any-desc atom spawns
    both verdicts on BOTH sides, so every refined world (whatever its
    verdict bit) is covered by the coarse world with the same bit. -/
theorem splitP1Und_cov {x : «String»} {b : Bool} {dec : VTy → Bool}
    {w' w : World} {v' : World} (hdec : DecAgree w.η dec) (h : worldLe w' w)
    (hv' : v' ∈ splitP1Und x b dec w') :
    ∃ v ∈ splitP1Und x b dec w, worldLe v' v := by
  obtain ⟨hη, hΓ, hσ, hcovΓ, hcovσ⟩ := h
  rw [← hη] at hdec
  cases hl' : tyLookup w'.Γ x with
  | none => rw [splitP1Und, hl'] at hv'; cases hv'
  | some S' =>
      cases hl : tyLookup w.Γ x with
      | none =>
          have hsome := hΓ.1 x
          rw [hl', hl] at hsome
          exact absurd hsome (by simp)
      | some S =>
          have hcovA : ∀ a' ∈ S', ∃ a ∈ S, atomCov w'.η a' a := by
            intro a' ha'
            obtain ⟨t, ht, htc⟩ := hcovΓ x S' (by rw [hl'])
            rw [hl] at ht
            have hSe : t = S := by simpa using ht.symm
            rw [hSe] at htc
            exact htc a' ha'
          have mkworldLe : ∀ (a' a : VTy) (hac : atomCov w'.η a' a) (c : Bool),
              worldLe
                { w' with Γ := (x, [a']) :: w'.Γ, σ := [.isValue (.boolean c)] :: w'.σ }
                { w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean c)] :: w.σ } := by
            intro a' a hac c
            exact ⟨hη, envLe_cons hΓ
              ⟨by simp [tyLe, tmoves, atomCov_tmoves hac],
                fun _ => List.cons_ne_nil _ _⟩,
              ⟨⟨tmoves_refl _, fun h => h⟩, hσ⟩,
              envCov_cons hcovΓ (atomCov_single hac),
              stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
          have hdescCover : ∀ {a' a : VTy}, a' = VTy.anyValue Ctor.desc →
              atomCov w'.η a' a → a = VTy.anyValue Ctor.desc := by
            intro a' a ha'D hac
            rw [ha'D] at hac
            have hmv := atomCov_tmoves hac
            cases a with
            | anyValue c =>
                cases c with
                | desc => rfl
                | undef | null | bool | num | str | obj _ | list =>
                    simp [tmovesV] at hmv
            | complN _ | complT | isValue _ | desc _ | notPresent =>
                simp [tmovesV] at hmv
          have hmemB : ∀ (a : VTy), a ∈ S → a = VTy.anyValue Ctor.desc →
              ∀ c : Bool,
                { w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean c)] :: w.σ }
                  ∈ splitP1Und x b dec w := by
            intro a ha haDesc c
            rw [splitP1Und, hl, List.mem_flatMap]
            refine ⟨a, ha, ?_⟩
            rw [haDesc]
            cases c <;> cases b <;>
              first
                | exact List.mem_cons.mpr (Or.inl rfl)
                | exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
          simp only [splitP1Und, hl', hl, List.mem_flatMap] at hv'
          obtain ⟨a', ha', hv'⟩ := hv'
          obtain ⟨a, ha, hac⟩ := hcovA a' ha'
          have hdd : dec a' = dec a := hdec hac
          by_cases ha'D : a' = VTy.anyValue Ctor.desc
          · rw [ha'D] at hv' hac
            rcases List.mem_cons.mp hv' with rfl | hm
            · exact ⟨{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean b)] :: w.σ },
                hmemB a ha (hdescCover rfl hac) b, mkworldLe _ _ hac b⟩
            · rcases List.mem_cons.mp hm with rfl | hlast
              · exact ⟨{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean !b)] :: w.σ },
                  hmemB a ha (hdescCover rfl hac) !b, mkworldLe _ _ hac !b⟩
              · cases hlast
          · simp only [splitP1At, List.mem_singleton] at hv'
            subst hv'
            by_cases haC : a = VTy.anyValue Ctor.desc
            · have hcb : (dec a' == b) = b ∨ (dec a' == b) = !b := by
                cases dec a' <;> cases b <;> simp
              rcases hcb with hcb | hcb
              · rw [hcb]
                exact ⟨{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean b)] :: w.σ },
                    hmemB a ha haC b, mkworldLe _ _ hac b⟩
              · rw [hcb]
                exact ⟨{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean !b)] :: w.σ },
                    hmemB a ha haC !b, mkworldLe _ _ hac !b⟩
            · refine ⟨{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean (dec a == b))] :: w.σ }, ?_, ?_⟩
              · rw [splitP1Und, hl, List.mem_flatMap]
                refine ⟨a, ha, ?_⟩
                cases a with
                | anyValue c =>
                    cases c with
                    | desc => exact absurd rfl haC
                    | undef | null | bool | num | str | obj _ | list =>
                        exact List.mem_singleton.mpr rfl
                | complN _ | complT | isValue _ | desc _ | notPresent =>
                    exact List.mem_singleton.mpr rfl
              · rw [← hdd]
                exact mkworldLe _ _ hac _

theorem splitP1Und_ne_of_worldLe {x : «String»} {b : Bool}
    {dec : VTy → Bool} {w' w : World} (h : worldLe w' w)
    (hne : splitP1Und x b dec w ≠ []) : splitP1Und x b dec w' ≠ [] := by
  obtain ⟨-, hΓ, -, -, -⟩ := h
  cases hl : tyLookup w.Γ x with
  | none => rw [splitP1Und, hl] at hne; exact absurd rfl hne
  | some S =>
      have hSne : S ≠ [] := by
        intro hS
        subst hS
        apply hne
        simp [splitP1Und, hl]
      obtain ⟨S', ht', hS'ne, -⟩ := hΓ.2.2 x S (by rw [hl]; simp) hSne
      have hl' : tyLookup w'.Γ x = some S' := by
        cases hlook : tyLookup w'.Γ x with
        | none => rw [hlook] at ht'; cases ht'
        | some U => rw [hlook] at ht'; simp_all
      obtain ⟨a', ha'⟩ := List.exists_mem_of_ne_nil S' hS'ne
      intro hnil
      have hsingle : ∀ (a : VTy), a ∈ S' → a ≠ VTy.anyValue Ctor.desc →
          ({ w' with Γ := (x, [a]) :: w'.Γ, σ := [.isValue (.boolean ((fun t => dec t == b) a))] :: w'.σ } : World)
            ∈ splitP1Und x b dec w' := by
        intro a ha hne
        simp only [splitP1Und, hl', List.mem_flatMap]
        refine ⟨a, ha, ?_⟩
        cases a with
        | anyValue c2 =>
            cases c2 with
            | desc => exact absurd rfl hne
            | undef | null | bool | num | str | obj _ | list =>
                exact List.mem_singleton.mpr rfl
        | complN _ | complT | isValue _ | desc _ | notPresent =>
            exact List.mem_singleton.mpr rfl
      have hbranch : ∃ u, u ∈ splitP1Und x b dec w' := by
        by_cases hdc : a' = VTy.anyValue Ctor.desc
        · subst hdc
          exact ⟨{ w' with Γ := (x, [VTy.anyValue Ctor.desc]) :: w'.Γ, σ := [.isValue (.boolean b)] :: w'.σ },
            by simp only [splitP1Und, hl', List.mem_flatMap]
               exact ⟨_, ha', List.mem_cons.mpr (Or.inl rfl)⟩⟩
        · exact ⟨_, hsingle a' ha' hdc⟩
      obtain ⟨u, hu⟩ := hbranch
      rw [hnil] at hu
      exact absurd hu (by simp)

/-- Coarse nonempty splitP1 stays nonempty refined. -/
theorem splitP1_ne_of_worldLe {x : «String»} {dec : VTy → Bool}
    {w' w : World} (h : worldLe w' w)
    (hne : splitP1 x dec w ≠ []) : splitP1 x dec w' ≠ [] := by
  obtain ⟨-, hΓ, -, -, -⟩ := h
  cases hl : tyLookup w.Γ x with
  | none => rw [splitP1, hl] at hne; exact absurd rfl hne
  | some S =>
      have hSne : S ≠ [] := by
        intro hS
        subst hS
        apply hne
        simp [splitP1, hl]
      obtain ⟨S', ht', hS'ne, -⟩ := hΓ.2.2 x S (by rw [hl]; simp) hSne
      have hl' : tyLookup w'.Γ x = some S' := by
        cases hlook : tyLookup w'.Γ x with
        | none => rw [hlook] at ht'; cases ht'
        | some U => rw [hlook] at ht'; simp_all
      intro hnil
      simp only [splitP1, hl'] at hnil
      obtain ⟨a', ha'⟩ := List.exists_mem_of_ne_nil S' hS'ne
      have hatom : splitP1At x dec w' a' ≠ [] := by
        simp only [splitP1At]
        cases hd : dec a' <;> simp [hd]
      obtain ⟨v', hv'⟩ := List.exists_mem_of_ne_nil _ hatom
      have hmem : v' ∈ S'.flatMap (splitP1At x dec w') :=
        List.mem_flatMap.mpr ⟨a', ha', hv'⟩
      rw [hnil] at hmem
      cases hmem

/-- Every `step1` success is a nonempty successor list. -/
theorem step1_some_ne (sigs : SigTable) (i : Instr) (w : World) :
    ∀ ws, step1 sigs i w = some ws → ws ≠ [] := by
  intro ws h
  cases i <;> simp only [step1] at h
  all_goals
    repeat' first
      | split at h
      | (obtain ⟨a, hb, hws⟩ := h; rw [← hws]; simp)
      | (rw [← h]; simp)
      | (injection h with hws; rw [← hws]; simp)
      | simp_all

/-- Fork lift: covered successor lists and covered continuations. -/
theorem fork_specLe {site : Instr} {ws' ws : Worlds} {k : World → TCResult}
    (hmate : ∀ u' ∈ ws', ∃ u ∈ ws, worldLe u' u)
    (hne : ws ≠ [] → ws' ≠ [])
    (hk : ∀ u' u, worldLe u' u → specLe (k u') (k u)) :
    specLe (forkTC site ws' k) (forkTC site ws k) := by
  cases ws with
  | nil => exact trivial
  | cons u0 us =>
      have hws' : ws' ≠ [] := hne (by simp)
      cases ws' with
      | nil => exact absurd rfl hws'
      | cons u0' us' =>
          cases hc : forkTC site (u0 :: us) k with
          | reject s w => exact trivial
          | flows fr =>
              have hfold : (u0 :: us).foldl
                  (fun acc u => mergeTC acc (k u)) noFlows = TCResult.flows fr := by
                simpa [forkTC] using hc
              obtain ⟨fr', hfr', hcov⟩ :=
                fold_specLe (J := k) (J' := k) (R := worldLe)
                  (u0 :: us) (u0' :: us') fr hmate hk hfold
              have hfork : forkTC site (u0' :: us') k = TCResult.flows fr' := by
                simpa [forkTC] using hfr'
              rw [hfork]
              exact hcov

/- ## LAYER XIVb: TERMINALITY TRANSFER (complementary to fork_specLe:
    fork_specLe carries falls-covariance; this layer carries EXIT
    preservation, needed wherever the capstone must conclude a
    refined fork TERMINATES because the coarse one did). -/

def worldsLe (ws' ws : Worlds) : Prop :=
  ∀ u' ∈ ws', ∃ u ∈ ws, worldLe u' u

/-- Merge of two terminal flows is terminal. -/
theorem mergeTC_partial {f₁ f₂ : Flows}
    (h₁ : partialTerminal f₁ = Bool.true) (h₂ : partialTerminal f₂ = Bool.true) :
    partialTerminal { exits := f₁.exits || f₂.exits, throws := f₁.throws || f₂.throws,
                      falls := f₁.falls ++ f₂.falls,
                      diverges := f₁.diverges || f₂.diverges,
                      assumes := f₁.assumes ++ f₂.assumes } = Bool.true := by
  simp only [partialTerminal, List.isEmpty_iff] at h₁ h₂ ⊢
  rw [h₁, h₂, List.append_eq_nil_iff]
  exact ⟨rfl, rfl⟩

/-- Extraction from a noFlows-seeded fold that is flows: every
    component is flows. (By fold_merge_flows with acc = noFlows.) -/
theorem fold_all_flows {J : World → TCResult} :
    ∀ (ws : Worlds) (fb : Flows),
      ws.foldl (fun acc u => mergeTC acc (J u)) noFlows = TCResult.flows fb →
      ∀ u ∈ ws, ∃ fbu, J u = TCResult.flows fbu := by
  intro ws fb heq u hu
  have hnr : ∀ s w, ws.foldl (fun acc u => mergeTC acc (J u)) noFlows
      ≠ TCResult.reject s w := by
    intro s w hsw
    rw [hsw] at heq
    exact TCResult.noConfusion heq
  obtain ⟨hmem, -⟩ := fold_merge_flows J ws noFlows hnr
  exact hmem u hu

theorem fold_falls_nil {J : World → TCResult} :
    ∀ (ws : Worlds) (fb : Flows),
      ws.foldl (fun acc u => mergeTC acc (J u)) noFlows = TCResult.flows fb
        → partialTerminal fb = Bool.true
        → ∀ u ∈ ws, ∀ fbu, J u = TCResult.flows fbu → fbu.falls = [] := by
  intro ws fb heq hterm u hu fbu hJu
  have hnr : ∀ s w, ws.foldl (fun acc u => mergeTC acc (J u)) noFlows
      ≠ TCResult.reject s w := by
    intro s w hsw
    rw [hsw] at heq
    exact TCResult.noConfusion heq
  obtain ⟨-, heqf⟩ := fold_merge_flows J ws noFlows hnr
  -- fb IS the merged record (flows-inj on the two fold equations)
  have hinj2 : TCResult.flows fb = TCResult.flows
      { exits := exitsT noFlows || ws.any (fun a => exitsT (J a)),
        throws := throwsT noFlows || ws.any (fun a => throwsT (J a)),
        falls := fallsT noFlows ++ ws.flatMap (fun a => fallsT (J a)),
        diverges := divergesT noFlows || ws.any (fun a => divergesT (J a)),
        assumes := assumesT noFlows ++ ws.flatMap (fun a => assumesT (J a)) } :=
    heq.symm.trans heqf
  have hfb2 := TCResult.flows.inj hinj2
  subst hfb2
  have hfl : (fallsT noFlows ++ ws.flatMap (fun a => fallsT (J a))) = [] :=
    List.isEmpty_iff.mp (by simpa only [partialTerminal] using hterm)
  have hsplit := List.append_eq_nil_iff.mp hfl
  have h2 : ws.flatMap (fun a => fallsT (J a)) = [] := hsplit.2
  cases hfb : fbu.falls with
  | nil => simpa [fallsT, noFlows] using hfl
  | cons x xs =>
      exfalso
      -- total falls include the component's falls (x :: xs)
      have hmem' : x ∈ fallsT (J u) := by
        have h1 : fallsT (J u) = fbu.falls := by
          show (match J u with
            | TCResult.flows f => f.falls
            | TCResult.reject _ _ => []) = fbu.falls
          rw [hJu]
        rw [h1, hfb]
        exact List.mem_cons.mpr (Or.inl rfl)
      have hx : x ∈ ws.flatMap (fun a => fallsT (J a)) :=
        List.mem_flatMap.mpr ⟨u, hu, hmem'⟩
      rw [h2] at hx
      cases hx

/-- flatMap of falls is empty when every world's falls are. -/
theorem flatMap_falls_nil {J : World → TCResult} :
    ∀ ws, (∀ u ∈ ws, fallsT (J u) = [])
      → List.flatMap (fun a => fallsT (J a)) ws = [] := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons u us ih =>
      intro hall
      have h1 : fallsT (J u) = [] := hall u (List.mem_cons.mpr (Or.inl rfl))
      have h2 : ∀ x ∈ us, fallsT (J x) = [] := by
        intro x hx; exact hall x (List.mem_cons.mpr (Or.inr hx))
      show fallsT (J u) ++ List.flatMap (fun a => fallsT (J a)) us = []
      rw [h1, ih h2]
      rfl

/- ## Proof layer XXII: the vacOk-seeded verdict fork lift (kIte) -/

theorem fold_vac_falls {α : Type} {J : α → TCResult} :
    ∀ (ts : List α) (fb : Flows),
      ts.foldl (fun x a => mergeTC x (J a)) vacOk = TCResult.flows fb →
      (∀ a ∈ ts, ∃ f, J a = TCResult.flows f)
      ∧ fb.falls = ts.flatMap (fun a => fallsT (J a)) := by
  intro ts fb h
  have hnr : ∀ s w, ts.foldl (fun x a => mergeTC x (J a)) vacOk
      ≠ TCResult.reject s w := ne_reject_of_flows h
  obtain ⟨hcomp, heq⟩ := fold_merge_flows J ts vacOk hnr
  refine ⟨hcomp, ?_⟩
  have hfall : fb.falls = fallsT vacOk ++ ts.flatMap (fun a => fallsT (J a)) := by
    have hres : TCResult.flows fb = TCResult.flows
        { exits := exitsT vacOk || ts.any (fun a => exitsT (J a)),
          throws := throwsT vacOk || ts.any (fun a => throwsT (J a)),
          falls := fallsT vacOk ++ ts.flatMap (fun a => fallsT (J a)),
          diverges := divergesT vacOk || ts.any (fun a => divergesT (J a)),
          assumes := assumesT vacOk ++ ts.flatMap (fun a => assumesT (J a)) } :=
      h.symm.trans heq
    exact congrArg Flows.falls (TCResult.flows.inj hres)
  rw [hfall]
  simp [fallsT, vacOk]

theorem fold_specLe_vac {α β : Type} {J : α → TCResult} {J' : β → TCResult}
    {R : β → α → Prop} :
    ∀ (ws : List α) (ws' : List β) (fr : Flows),
      (∀ b ∈ ws', ∃ a ∈ ws, R b a) →
      (∀ b a, R b a → specLe (J' b) (J a)) →
      ws.foldl (fun x a => mergeTC x (J a)) vacOk = TCResult.flows fr →
      ∃ fr', ws'.foldl (fun x b => mergeTC x (J' b)) vacOk = TCResult.flows fr'
        ∧ ∀ v ∈ fr'.falls, ∃ u ∈ fr.falls, worldLe v u := by
  intro ws ws' fr hmate hpoint hcoarse
  obtain ⟨hccomp, hcfalls⟩ := fold_vac_falls ws fr hcoarse
  have hcomp' : ∀ b ∈ ws', ∃ f, J' b = TCResult.flows f := by
    intro b hb
    obtain ⟨a, ha, hR⟩ := hmate b hb
    obtain ⟨fa, hfa⟩ := hccomp a ha
    have hpb := hpoint b a hR
    rw [hfa] at hpb
    obtain ⟨fb', hfb', -⟩ := specLe_flows_elim hpb
    exact ⟨fb', hfb'⟩
  obtain ⟨fr', hfr'⟩ := fold_flows_exists ws' vacOk ⟨_, rfl⟩ hcomp'
  have hcfalls' := (fold_vac_falls ws' fr' hfr').2
  refine ⟨fr', hfr', ?_⟩
  intro v hv
  rw [hcfalls'] at hv
  obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.mp hv
  obtain ⟨a, ha, hR⟩ := hmate b hb
  obtain ⟨fa, hfa⟩ := hccomp a ha
  have hpb := hpoint b a hR
  rw [hfa] at hpb
  obtain ⟨fb', hfb', hcov⟩ := specLe_flows_elim hpb
  have hvb' : v ∈ fb'.falls := by
    rw [hfb'] at hvb
    exact hvb
  obtain ⟨u, hu, hle⟩ := hcov v hvb'
  refine ⟨u, ?_, hle⟩
  rw [hcfalls]
  exact List.mem_flatMap.mpr ⟨a, ha, by rw [hfa]; exact hu⟩

/-- The per-atom `kIte` verdict body (a named `match` so that
    dependent elimination never has to reduce a match in the goal). -/
def iteVerdict (sigs : SigTable) (r : Ty) (t e rest : List Instr)
    (σ' : List Ty) (w : World) : VTy → TCResult
  | .isValue (.boolean Bool.true) =>
      checkSeq sigs r { w with σ := σ' } (t ++ rest)
  | .isValue (.boolean Bool.false) =>
      checkSeq sigs r { w with σ := σ' } (e ++ rest)
  | .anyValue .bool =>
      mergeTC (checkSeq sigs r { w with σ := σ' } (t ++ rest))
        (checkSeq sigs r { w with σ := σ' } (e ++ rest))
  | _ => .reject (.kIte t e) "kIte: verdict is not boolean"

/-- Verdict-atom refinement for `kIte`-style folds.  A refined
    verdict atom that moves to a coarse one is either the same
    singleton verdict (IH) or the boolean union (both IH branches). -/
theorem iteVerdict_spec {sigs : SigTable} {r : Ty} {rest t e : List Instr}
    {w' w : World} {σr σc : List Ty}
    (ht : specLe (checkSeq sigs r { w' with σ := σr } (t ++ rest))
                 (checkSeq sigs r { w with σ := σc } (t ++ rest)))
    (he : specLe (checkSeq sigs r { w' with σ := σr } (e ++ rest))
                 (checkSeq sigs r { w with σ := σc } (e ++ rest)))
    {a' a : VTy} (hmv : tmovesV a' a = Bool.true) :
    specLe (iteVerdict sigs r t e rest σr w' a')
      (iteVerdict sigs r t e rest σc w a) := by
  revert hmv
  cases a with
  | complN p => intro hmv; exact trivial
  | complT => intro hmv; exact trivial
  | desc fs => intro hmv; exact trivial
  | notPresent => intro hmv; exact trivial
  | anyValue c =>
      cases c with
      | bool =>
          cases a' with
          | anyValue c' =>
              intro hmv
              simp_all [iteVerdict, tmovesV, decide_eq_true_eq]
              exact specLe_merge ht he
          | isValue v' =>
              cases v' with
              | boolean b' =>
                  cases b'
                  · intro hmv
                    simp_all [iteVerdict, tmovesV, decide_eq_true_eq, beq_iff_eq]
                    exact specLe_merge_left he
                  · intro hmv
                    simp_all [iteVerdict, tmovesV, decide_eq_true_eq]
                    exact specLe_merge_right ht
              | _ => intro hmv; simp_all [iteVerdict, tmovesV, tagOf]
          | _ => intro hmv; simp_all [iteVerdict, tmovesV, tagOf]
      | _ => intro hmv; exact trivial
  | isValue v =>
      cases v with
      | boolean b =>
          cases b
          · cases a' with
            | isValue w =>
                cases w with
                | boolean b' =>
                    cases b'
                    · intro hmv
                      simp_all [iteVerdict, tmovesV, beq_iff_eq]
                    · intro hmv
                      simp_all [iteVerdict, tmovesV, beq_iff_eq]
                | _ => intro hmv; simp_all [iteVerdict, tmovesV, tagOf]
            | _ => intro hmv; simp_all [iteVerdict, tmovesV, tagOf]
          · cases a' with
            | isValue w =>
                cases w with
                | boolean b' =>
                    cases b'
                    · intro hmv
                      simp_all [iteVerdict, tmovesV, beq_iff_eq]
                    · intro hmv
                      simp_all [iteVerdict, tmovesV, beq_iff_eq]
                | _ => intro hmv; simp_all [iteVerdict, tmovesV, tagOf]
            | _ => intro hmv; simp_all [iteVerdict, tmovesV, tagOf]
      | _ => intro hmv; exact trivial
theorem markDebt_specLe (why : «String») {r' r : TCResult}
    (h : specLe r' r) : specLe (markDebt why r') (markDebt why r) := by
  cases r with
  | reject s w => exact trivial
  | flows f =>
      obtain ⟨f', rfl, hcov⟩ := specLe_flows_elim h
      simpa [markDebt, specLe] using hcov

theorem anyOf_bare (cs : List Ctor) :
    ∀ b ∈ anyOf cs, isBareVTy b = Bool.true := by
  intro b hb
  simp only [anyOf, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  simp [isBareVTy]

theorem typeMask_bare (s : «String») :
    ∀ b ∈ typeMask s, isBareVTy b = Bool.true := by
  intro b hb
  unfold typeMask at hb
  split at hb <;> simp_all [isBareVTy]

theorem markDebt_specLe_left (why : «String») {r' r : TCResult}
    (h : specLe r' r) : specLe (markDebt why r') r := by
  cases r with
  | reject s w => exact trivial
  | flows f =>
      obtain ⟨f', rfl, hcov⟩ := specLe_flows_elim h
      simpa [markDebt, specLe] using hcov

theorem markDebt_specLe_right (why : «String») {r' r : TCResult}
    (h : specLe r' r) : specLe r' (markDebt why r) := by
  cases r with
  | reject s w => exact trivial
  | flows f =>
      obtain ⟨f', rfl, hcov⟩ := specLe_flows_elim h
      simpa [markDebt, specLe] using hcov

def assertVerdict (sigs : SigTable) (r : Ty) (rest : List Instr)
    (σ' : List Ty) (w : World) (a : VTy) : TCResult :=
  match a with
  | .isValue (.boolean Bool.true) => checkSeq sigs r { w with σ := σ' } rest
  | .isValue (.boolean Bool.false) | .anyValue .bool =>
      markDebt "assert obligation not discharged"
        (checkSeq sigs r { w with σ := σ' } rest)
  | _ => .reject .kAssert "assert: verdict is not boolean"

theorem assertVerdict_spec (sigs : SigTable) (r : Ty) (rest : List Instr)
    {w' w : World} {σr σc : List Ty}
    (h : specLe (checkSeq sigs r { w' with σ := σr } rest)
                (checkSeq sigs r { w with σ := σc } rest))
    {a' a : VTy} (hmv : tmovesV a' a = Bool.true) :
    specLe (assertVerdict sigs r rest σr w' a')
      (assertVerdict sigs r rest σc w a) := by
  cases a with
  | isValue v =>
      cases v with
      | boolean b => cases b <;> cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | number n => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | str st => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | listV l => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | compl ab vv => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | obj loc => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | descV d => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | undefined => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | null => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
  | anyValue c =>
      cases c with
      | bool =>
          cases a' with
          | isValue v => cases v <;> (first | (rename_i b; cases b) | skip) <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
          | _ => simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | undef => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | null => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | num => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | str => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | list => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | obj => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
      | desc => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
  | complN pp => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
  | complT => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
  | desc fs => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)
  | notPresent => cases a' <;> simp_all only [assertVerdict, tmovesV, tagOf, beq_iff_eq, decide_eq_true_eq] <;> try subst_vars <;> first | exact h | exact markDebt_specLe _ h | exact markDebt_specLe_left _ h | exact markDebt_specLe_right _ h | exact trivial | exact absurd hmv (by simp)

theorem testTypeP_bare (p : Prim) {T : Ty} (h : testTypeP p = some T) :
    ∀ b ∈ T, isBareVTy b = Bool.true := by
  cases p <;> simp only [testTypeP] at h
  all_goals
    cases h
    all_goals
      intro b hb
      first
      | exact anyOf_bare _ b hb
      | exact typeMask_bare _ b hb
      | (cases b <;> simp_all [isBareVTy, objT])

theorem markThrow_specLe (sigs : SigTable) (ex : Expr) {r' r : TCResult}
    (h : specLe r' r) : specLe (markThrow sigs ex r') (markThrow sigs ex r) := by
  cases r with
  | reject s w => exact trivial
  | flows f =>
      obtain ⟨f', rfl, hcov⟩ := specLe_flows_elim h
      simpa [markThrow, specLe] using hcov

theorem mem_dropLast_subset {α : Type} : ∀ (l : List α) {a : α}, a ∈ l.dropLast → a ∈ l
  | [], a, h => by simp at h
  | [_], a, h => by simp at h
  | x :: y :: ys, a, h => by
      simp only [List.dropLast_cons_cons] at h
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [List.mem_cons] using mem_dropLast_subset (y :: ys) h)

theorem popTy_some_nil_cov {T t' t : Ty} {σ' σ : List Ty}
    (hslot : slotLe t' t) (hrest : stackLe σ' σ)
    (hp : popTy T (t :: σ) = some []) :
    ∃ hnil : σ' = [], popTy T (t' :: σ') = some [] := by
  have hp0 := popTy_cov hslot hrest hp
  have hσnil : σ = [] := by
    simp only [popTy] at hp
    by_cases htm : tmoves t T = Bool.true
    · rw [if_pos htm] at hp
      injection hp with h
    · rw [if_neg htm] at hp
      cases hp
  subst σ
  have hσ'nil : σ' = [] := by
    cases σ' with
    | nil => rfl
    | cons u us => simp [stackLe] at hrest
  exact ⟨hσ'nil, by simpa [hσ'nil] using hp0⟩

theorem tmoves_class_down {t' t : Ty} {c : Ctor} (hslot : slotLe t' t)
    (hm : tmoves t [.anyValue c] = Bool.true) :
    tmoves t' [.anyValue c] = Bool.true := by
  unfold slotLe at hslot
  unfold tmoves at hm ⊢
  have hcov : tmoves t' t = Bool.true := hslot.1
  unfold tmoves at hcov
  simp only [List.all_eq_true] at hm ⊢ hcov
  intro a' ha'
  obtain ⟨a, ha, ha'a⟩ := List.any_eq_true.mp (hcov a' ha')
  obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp (hm a ha)
  simp only [List.mem_singleton] at hb
  subst b
  exact List.any_eq_true.mpr ⟨VTy.anyValue c, by simp, tmovesV_trans ha'a hab⟩

theorem fold_worlds_specLe (sigs : SigTable) (r : Ty) (rest : List Instr)
    (hstep : ∀ u v : World, worldLe u v →
      specLe (checkSeq sigs r u rest) (checkSeq sigs r v rest)) :
    ∀ fs' fs : List World,
      (∀ u ∈ fs', ∃ v ∈ fs, worldLe u v) →
      specLe
        (fs'.foldl (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows)
        (fs.foldl (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows) := by
  intro fs' fs hcov
  cases hf : fs.foldl (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows with
  | reject s why => exact trivial
  | flows fr =>
      obtain ⟨fr', hfr', hfrcov⟩ := fold_specLe fs fs' fr hcov hstep hf
      cases hf' : fs'.foldl (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows with
      | reject s why =>
          rw [hf'] at hfr'
          cases hfr'
      | flows fr0 =>
          have hfr0 : fr0 = fr' := by
            injection (hf'.symm.trans hfr') with heq
          cases hfr0
          exact hfrcov

theorem boolBranchTC_specLe {site : Instr} {ts' ts : Ty}
    {true' true false' false : TCResult}
    (hmate : ∀ b ∈ ts', ∃ a ∈ ts, tmovesV b a = Bool.true)
    (htrue : specLe true' true) (hfalse : specLe false' false) :
    specLe (boolBranchTC site ts' true' false')
      (boolBranchTC site ts true false) := by
  have hpoint : ∀ b a, tmovesV b a = Bool.true →
      specLe
        (match b with
         | .isValue (.boolean Bool.true) => true'
         | .isValue (.boolean Bool.false) => false'
         | .anyValue .bool => mergeTC true' false'
         | _ => .reject site "loop verdict is not boolean")
        (match a with
         | .isValue (.boolean Bool.true) => true
         | .isValue (.boolean Bool.false) => false
         | .anyValue .bool => mergeTC true false
         | _ => .reject site "loop verdict is not boolean") := by
    intro b a hba
    cases b with
    | isValue v =>
        cases v with
        | boolean b =>
            cases b with
            | true =>
                cases a with
                | isValue v =>
                    cases v with
                    | boolean b =>
                        cases b with
                        | true => exact htrue
                        | false => simp [tmovesV] at hba
                    | _ => simp [tmovesV, tagOf] at hba
                | anyValue c =>
                    cases c with
                    | bool =>
                        show specLe true' (mergeTC true false)
                        exact specLe_merge_right htrue
                    | _ => simp [tmovesV, tagOf] at hba
                | _ => simp [tmovesV] at hba
            | false =>
                cases a with
                | isValue v =>
                    cases v with
                    | boolean b =>
                        cases b with
                        | true => simp [tmovesV] at hba
                        | false => exact hfalse
                    | _ => simp [tmovesV, tagOf] at hba
                | anyValue c =>
                    cases c with
                    | bool =>
                        show specLe false' (mergeTC true false)
                        exact specLe_merge_left hfalse
                    | _ => simp [tmovesV, tagOf] at hba
                | _ => simp [tmovesV] at hba
        | _ =>
            cases a with
            | isValue v =>
                cases v with
                | boolean b => cases b <;> simp [tmovesV] at hba
                | _ => exact trivial
            | anyValue c =>
                cases c with
                | bool => simp [tmovesV, tagOf] at hba
                | _ => exact trivial
            | complN p | complT | desc _ | notPresent => exact trivial
    | anyValue c =>
        cases c with
        | bool =>
            cases a with
            | anyValue c =>
                cases c with
                | bool => exact specLe_merge htrue hfalse
                | _ => simp [tmovesV] at hba
            | _ => simp [tmovesV, tagOf] at hba
        | _ =>
            cases a with
            | isValue v =>
                cases v with
                | boolean b => cases b <;> simp [tmovesV] at hba
                | _ => exact trivial
            | anyValue c =>
                cases c with
                | bool => simp [tmovesV] at hba
                | _ => exact trivial
            | complN p | complT | desc _ | notPresent => exact trivial
    | complN p | complT | desc _ | notPresent =>
        cases a with
        | isValue v =>
            cases v with
            | boolean b => cases b <;> simp [tmovesV] at hba
            | _ => simp [tmovesV, tagOf] at hba
        | anyValue c =>
            cases c with
            | bool => simp [tmovesV] at hba
            | _ => exact trivial
        | complN p | complT | desc _ | notPresent => exact trivial
  unfold boolBranchTC
  cases hcoarse : ts.foldl
      (fun acc a => mergeTC acc
        (match a with
         | .isValue (.boolean Bool.true) => true
         | .isValue (.boolean Bool.false) => false
         | .anyValue .bool => mergeTC true false
         | _ => .reject site "loop verdict is not boolean"))
      vacOk with
  | reject s why => exact trivial
  | flows fr =>
      obtain ⟨fr', hfr', hcov⟩ :=
        fold_specLe_vac
          (J := fun a => match a with
            | .isValue (.boolean Bool.true) => true
            | .isValue (.boolean Bool.false) => false
            | .anyValue .bool => mergeTC true false
            | _ => .reject site "loop verdict is not boolean")
          (J' := fun a => match a with
            | .isValue (.boolean Bool.true) => true'
            | .isValue (.boolean Bool.false) => false'
            | .anyValue .bool => mergeTC true' false'
            | _ => .reject site "loop verdict is not boolean")
          (R := fun b a => tmovesV b a = Bool.true) ts ts' fr hmate hpoint hcoarse
      cases hres : ts'.foldl
          (fun acc a => mergeTC acc
            (match a with
             | .isValue (.boolean Bool.true) => true'
             | .isValue (.boolean Bool.false) => false'
             | .anyValue .bool => mergeTC true' false'
             | _ => .reject site "loop verdict is not boolean"))
          vacOk with
      | reject s why =>
          rw [hres] at hfr'
          cases hfr'
      | flows fr2 =>
          have hfr2 : fr2 = fr' :=
            TCResult.flows.inj (hres.symm.trans hfr')
          rw [hfr2]
          exact hcov

theorem genericJoinEnv_lookup_mem (η : HeapCallableTy) (Γ : TyEnv)
    (ws : Worlds) : ∀ (xs : List String) (x : String), x ∈ xs ->
    tyLookup (genericJoinEnv η Γ ws xs) x = some (genericJoinBinding η Γ ws xs x) := by
  intro xs
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      intro x hx
      by_cases hxy : x = y
      · subst hxy
        simp only [genericJoinEnv, List.map_cons, List.cons_append, tyLookup,
          beq_self_eq_true, if_true]
      · simp only [genericJoinEnv, List.map_cons, List.cons_append, tyLookup,
          beq_iff_eq]
        rw [if_neg (by
          have hyx : ¬(y = x) := fun he => hxy he.symm
          simp [hyx])]
        exact ih x (by
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxy
          · exact h)

theorem envGenericStable_genericJoinEnv (η : HeapCallableTy) (Γ : TyEnv)
    (ws : Worlds) (xs : List String) :
    envGenericStable η (genericJoinEnv η Γ ws xs) ws xs = Bool.true := by
  unfold envGenericStable
  simp only [List.all_eq_true]
  intro x hx
  simp only [lookupTyOrAbsent]
  rw [genericJoinEnv_lookup_mem η Γ ws xs x hx]
  rfl

theorem genericJoinEnv_envLe {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {ws' ws : Worlds} {xs : List String}
    (h : envLe Γ' Γ) :
    envLe (genericJoinEnv η Γ' ws' xs) (genericJoinEnv η Γ ws xs) := by
  induction xs with
  | nil => simpa [genericJoinEnv] using h
  | cons x ys ih =>
      simp only [genericJoinEnv, List.map_cons, List.cons_append]
      exact envLe_cons ih (slotLe_refl _)

theorem genericJoinEnv_envCov {η : HeapCallableTy} {Γ' Γ : TyEnv}
    {ws' ws : Worlds} {xs : List String}
    (h : envCov η Γ' Γ) :
    envCov η (genericJoinEnv η Γ' ws' xs) (genericJoinEnv η Γ ws xs) := by
  induction xs with
  | nil => simpa [genericJoinEnv] using h
  | cons x ys ih =>
      simp only [genericJoinEnv, List.map_cons, List.cons_append]
      exact envCov_cons ih (tyCov_refl _ _)

theorem worldsStacksEmpty_cov {ws' ws : Worlds}
    (hcov : ∀ v' ∈ ws', ∃ v ∈ ws, worldLe v' v)
    (h : worldsStacksEmpty ws = Bool.true) :
    worldsStacksEmpty ws' = Bool.true := by
  unfold worldsStacksEmpty
  simp only [List.all_eq_true]
  intro v' hv'
  obtain ⟨v, hv, hle⟩ := hcov v' hv'
  have hlen := (hle.2.2.1 : stackLe v'.σ v.σ)
  rw [worldsStacksEmpty, List.all_eq_true] at h
  have hvac := h v hv
  cases hσ : v.σ with
  | nil =>
      cases hσ' : v'.σ with
      | nil => rfl
      | cons a as => simp [hσ, hσ', stackLe] at hlen
  | cons a as =>
      rw [hσ] at hvac
      simp at hvac

theorem isBoolSing_cover {η : HeapCallableTy} {b : Bool} {a' a : VTy}
    (hac : atomCov η a' a) (ha : isBoolSing b a = Bool.true) :
    isBoolSing b a' = Bool.true := by
  simp only [isBoolSing] at ha ⊢
  cases a' <;> cases a <;> simp_all [atomCov, tmovesV]

theorem boolOnlyTrue_cov {t' t : Ty} {η : HeapCallableTy}
    (hslot : slotLe t' t) (hcov : tyCov η t' t)
    (hd : boolOnlyTrue t = Bool.true) :
    boolOnlyTrue t' = Bool.true := by
  obtain ⟨hany, hall⟩ := Bool.and_eq_true_iff.mp hd
  rw [List.any_eq_true] at hany
  rw [List.all_eq_true] at hall
  have hne : t ≠ [] := by
    intro hempty
    simp [hempty] at hany
  have htne' : t' ≠ [] := hslot.2 hne
  cases htt : t' with
  | nil => exact absurd htt htne'
  | cons b bs =>
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rw [List.any_eq_true]
        refine ⟨b, by simp [htt], ?_⟩
        obtain ⟨a, ha, hac⟩ := hcov b (by simp [htt])
        exact isBoolSing_cover hac (hall a ha)
      · rw [List.all_eq_true]
        intro c hc
        have hct : c ∈ t' := by rw [htt]; exact hc
        obtain ⟨a, ha, hac⟩ := hcov c hct
        exact isBoolSing_cover hac (hall a ha)

/-- The for-each element binding (the normalized singleton of v) sits
    under anyT (the class-atom element world) with decider agreement:
    a non-object value is covered by its own class; an object
    singleton by the class carrying its heap callability. -/
theorem normAtom_tyCov_anyT {η : HeapCallableTy} (v : JSValue) :
    tyCov η [normalizeAtom η (VTy.isValue v)] anyT := by
  intro a ha
  have ha' : a = normalizeAtom η (VTy.isValue v) := (List.mem_singleton.mp ha)
  subst ha'
  refine ⟨VTy.anyValue (match v with
      | .obj l => Ctor.obj (η l) | _ => tagOf v), ?_, ?_⟩
  · cases v with
    | obj l =>
        show VTy.anyValue (Ctor.obj (η l)) ∈ anyT
        obtain ⟨b, hb⟩ : ∃ b, η l = b := ⟨η l, rfl⟩
        refine List.mem_map.mpr ⟨Ctor.obj b, ?_, by rw [hb]⟩
        cases b <;> simp [anyTags, langTags, objTags]
    | undefined | null | boolean _ | number _ | str _ | listV _
    | descV _ | compl _ _ => simp [anyT, anyOf, anyTags, langTags, objTags, tagOf]
  · refine atomCov_flat_intro ?_ ?_ (by
      intro hcon; obtain ⟨p, q, heq, heq2⟩ := hcon; simp_all)
    · cases v <;> simp [normalizeAtom, tmovesV]
    · intro f dec hf
      unfold predDecide at hf
      split at hf
      · injection hf with hf'; subst hf'; cases v <;> simp [normalizeAtom]
      · injection hf with hf'; subst hf'; cases v <;> simp [normalizeAtom]
      · injection hf with hf'; subst hf'; cases v <;>
          simp [normalizeAtom, isCallableAtom, tagOf]
      · exact absurd hf (by simp)

theorem normAtom_tyLe_anyT {η : HeapCallableTy} (v : JSValue) :
    tyLe [normalizeAtom η (VTy.isValue v)] anyT := by
  unfold tyLe tmoves
  cases v <;>
    simp [normalizeAtom, anyT, anyOf, anyTags, langTags, objTags, tagOf, tmovesV]

theorem normAtom_slotLe_anyT {η : HeapCallableTy} (v : JSValue) :
    slotLe [normalizeAtom η (VTy.isValue v)] anyT :=
  ⟨normAtom_tyLe_anyT v, fun _ => List.cons_ne_nil _ _⟩

theorem single_tyLe_anyT {a : VTy} {c : Ctor} (hc : c ∈ anyTags)
    (hmv : tmovesV a (.anyValue c) = Bool.true) : tyLe [a] anyT := by
  unfold tyLe tmoves
  simp only [List.all_cons, List.all_nil, Bool.true_and, Bool.and_true]
  rw [List.any_eq_true]
  exact ⟨.anyValue c, List.mem_map.mpr ⟨c, hc, rfl⟩, hmv⟩

theorem anyT_mem_desc : (VTy.anyValue Ctor.desc) ∈ anyT :=
  List.mem_map.mpr ⟨Ctor.desc, by decide, rfl⟩

theorem anyT_mem (c : Ctor) (hc : c ∈ anyTags) : (VTy.anyValue c) ∈ anyT :=
  List.mem_map.mpr ⟨c, hc, rfl⟩

theorem checkRepeatWhileCore_specLe {sigs : SigTable} {r : Ty}
    {w' w : World} {c : Expr} {body rest : List Instr}
    {entryTy' entryTy : Option Ty}
    {bodyEntry' bodyEntry bodyInvariant' bodyInvariant : TCResult}
    {tailEntry' tailEntry tailInvariant' tailInvariant : Unit → TCResult}
    (hw : worldLe w' w)
    (hentry : ∀ t, entryTy = some t →
      ∃ t', entryTy' = some t' ∧ slotLe t' t)
    (hbodyEntry : specLe bodyEntry' bodyEntry)
    (hbodyInvariant : specLe bodyInvariant' bodyInvariant)
    (htailEntry : specLe (tailEntry' ()) (tailEntry ()))
    (htailInvariant : specLe (tailInvariant' ()) (tailInvariant ())) :
    specLe (checkRepeatWhileCore sigs r w' c body rest entryTy'
      bodyEntry' bodyInvariant' tailEntry' tailInvariant')
      (checkRepeatWhileCore sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant) := by
  obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := hw
  cases hσ : w.σ with
  | cons a σ =>
      simp_all [checkRepeatWhileCore]
      exact trivial
  | nil =>
      have hσ' : w'.σ = [] := by
        cases hσs : w'.σ with
        | nil => rfl
        | cons a as => simp [hσs, hσ, stackLe] at hσle
      cases he : entryTy with
      | none =>
          simp_all [checkRepeatWhileCore]
          exact trivial
      | some t =>
          obtain ⟨t', he', hslot⟩ := hentry t he
          cases hbool : tmoves t [.anyValue .bool] with
          | false =>
              simp_all [checkRepeatWhileCore]
              exact trivial
          | true =>
              have hbool' : tmoves t' [.anyValue .bool] = Bool.true :=
                tmoves_trans hslot.1 hbool
              cases hb : bodyEntry with
              | reject site why =>
                  simp_all [checkRepeatWhileCore]
                  exact trivial
              | flows fb =>
                  rw [hb] at hbodyEntry
                  obtain ⟨fb', hbr, hbcov⟩ := specLe_flows_elim hbodyEntry
                  cases hneu : worldsStacksEmpty fb.falls with
                  | false =>
                      simp_all [checkRepeatWhileCore]
                      exact trivial
                  | true =>
                      have hneu' : worldsStacksEmpty fb'.falls = Bool.true :=
                        worldsStacksEmpty_cov hbcov hneu
                      have hJ : worldLe
                          { w' with Γ := (genericJoinEnv w'.η w'.Γ fb'.falls
                              (instrsWrites body)) }
                          { w with Γ := (genericJoinEnv w.η w.Γ fb.falls
                              (instrsWrites body)) } :=
                        ⟨hη,
                          genericJoinEnv_envLe (ws' := fb'.falls) (ws := fb.falls) hΓ,
                          hσle,
                          genericJoinEnv_envCov (ws' := fb'.falls) (ws := fb.falls) hcovΓ,
                          hcovσ⟩
                      cases hc : typeOfE sigs
                          (genericJoinEnv w.η w.Γ fb.falls (instrsWrites body)) c with
                      | none =>
                          simp_all [checkRepeatWhileCore]
                          exact trivial
                      | some tj =>
                          obtain ⟨tj', hc', hjslot, hjcovTy⟩ := typeOfE_cov sigs
                            _ _ c hJ.2.1 hJ.2.2.2.1 tj hc
                          cases hboolj : tmoves tj [.anyValue .bool] with
                          | false =>
                              simp_all [checkRepeatWhileCore]
                              exact trivial
                          | true =>
                              have hboolj' : tmoves tj' [.anyValue .bool] = Bool.true :=
                                tmoves_trans hjslot.1 hboolj
                              cases hinv : bodyInvariant with
                              | reject site why =>
                                  simp_all [checkRepeatWhileCore]
                                  exact trivial
                              | flows fj =>
                                  rw [hinv] at hbodyInvariant
                                  obtain ⟨fj', hinvr, hjcov⟩ :=
                                    specLe_flows_elim hbodyInvariant
                                  cases hstable : worldsStacksEmpty fj.falls &&
                                      envGenericStable w.η
                                        (genericJoinEnv w.η w.Γ fb.falls
                                          (instrsWrites body)) fj.falls
                                        (instrsWrites body) with
                                  | false =>
                                      simp only [checkRepeatWhileCore, hσ, hσ', he,
                                        he', hbool, hbool', hb, hbr, hneu, hneu', hc,
                                        hc', hboolj, hboolj', hinv, hinvr, hstable,
                                        specLe]
                                      exact trivial
                                  | true =>
                                      have hneuj' : worldsStacksEmpty fj'.falls = Bool.true :=
                                        worldsStacksEmpty_cov hjcov
                                          (by
                                            have := Bool.and_eq_true_iff.mp hstable
                                            exact this.1)
                                      have hstable' : worldsStacksEmpty fj'.falls &&
                                          envGenericStable w'.η
                                            (genericJoinEnv w'.η w'.Γ fb'.falls
                                              (instrsWrites body)) fj'.falls
                                            (instrsWrites body) = Bool.true :=
                                        Bool.and_eq_true_iff.mpr ⟨hneuj',
                                          envGenericStable_genericJoinEnv w'.η w'.Γ
                                            fb'.falls (instrsWrites body)⟩
                                      cases hbt : boolOnlyTrue tj with
                                      | true =>
                                          have hbt' : boolOnlyTrue tj' = Bool.true :=
                                            boolOnlyTrue_cov hjslot hjcovTy hbt
                                          simp_all [checkRepeatWhileCore]
                                          exact specLe_flows_intro
                                            (fun v hv => by cases hv)
                                      | false =>
                                          cases ht : tailInvariant () with
                                          | reject site why =>
                                              simp_all [checkRepeatWhileCore]
                                              exact trivial
                                          | flows fr =>
                                              rw [ht] at htailInvariant
                                              obtain ⟨fr', htr, htcov⟩ :=
                                                specLe_flows_elim htailInvariant
                                              cases hbt' : boolOnlyTrue tj' with
                                              | true =>
                                                  simp_all [checkRepeatWhileCore]
                                                  exact specLe_flows_intro
                                                    (fun v hv => by cases hv)
                                              | false =>
                                                  simp_all [checkRepeatWhileCore]
                                                  exact specLe_flows_intro htcov

/-- checkForCore is worldLe-covariant in its parameters (mirrors
    checkRepeatWhileCore_specLe): the refined entry's falls join to a
    refinement of the coarse join, and every gate transfers. -/
theorem checkForCore_specLe {r : Ty} {w' w : World} {x : «String»}
    {body rest : List Instr} {site : Instr}
    {bodyEntry' bodyEntry bodyInvariant' bodyInvariant
     tailInvariant' tailInvariant : TCResult}
    (hw : worldLe w' w)
    (hbodyEntry : specLe bodyEntry' bodyEntry)
    (hbodyInvariant : specLe bodyInvariant' bodyInvariant)
    (htailInvariant : specLe tailInvariant' tailInvariant) :
    specLe (checkForCore r w' x body rest site
        bodyEntry' bodyInvariant' tailInvariant')
      (checkForCore r w x body rest site
        bodyEntry bodyInvariant tailInvariant) := by
  obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := hw
  cases hb : bodyEntry with
  | reject s why =>
      simp_all [checkForCore]
      exact trivial
  | flows fb =>
      rw [hb] at hbodyEntry
      obtain ⟨fb', hbr, hbcov⟩ := specLe_flows_elim hbodyEntry
      cases hneu : worldsStacksEmpty fb.falls with
      | false =>
          simp only [checkForCore, hbr, hneu, specLe]
          exact trivial
      | true =>
          have hneu' : worldsStacksEmpty fb'.falls = Bool.true :=
            worldsStacksEmpty_cov hbcov hneu
          cases hinv : bodyInvariant with
          | reject s why =>
              simp only [checkForCore, hbr, hinv, hneu, hneu', specLe]
              exact trivial
          | flows fj =>
              rw [hinv] at hbodyInvariant
              obtain ⟨fj', hinvr, hjcov⟩ := specLe_flows_elim hbodyInvariant
              by_cases hstack : worldsStacksEmpty fj.falls = Bool.true
              · by_cases hgen : envGenericStable w.η
                    (genericJoinEnv w.η w.Γ fb.falls (x :: instrsWrites body)) fj.falls
                    (x :: instrsWrites body) = Bool.true
                · have hneuj' : worldsStacksEmpty fj'.falls = Bool.true :=
                    worldsStacksEmpty_cov hjcov hstack
                  have hstable' : worldsStacksEmpty fj'.falls = Bool.true
                      ∧ envGenericStable w'.η
                        (genericJoinEnv w'.η w'.Γ fb'.falls (x :: instrsWrites body)) fj'.falls
                        (x :: instrsWrites body) = Bool.true :=
                    ⟨hneuj',
                      envGenericStable_genericJoinEnv w'.η w'.Γ fb'.falls
                        (x :: instrsWrites body)⟩
                  cases ht : tailInvariant with
                  | reject s why =>
                      simp only [checkForCore, hbr, hinvr, ht, hneu, hneu', hstack,
                        hgen, hstable', specLe]
                      exact trivial
                  | flows fr =>
                      rw [ht] at htailInvariant
                      obtain ⟨fr', htr, htcov⟩ := specLe_flows_elim htailInvariant
                      simp only [checkForCore, hbr, hinvr, htr, hneu, hneu', hstack,
                        hgen, hstable', specLe]
                      exact specLe_flows_intro htcov
                · simp only [checkForCore, hbr, hinvr, hneu, hneu', hstack, hgen,
                    specLe]
                  exact trivial
              · simp only [checkForCore, hbr, hinvr, hneu, hneu', hstack, specLe]
                exact trivial

theorem checkRepeatWhileAux_specLe {sigs : SigTable} {r : Ty}
    {w' w : World} {c : Expr} {body rest : List Instr}
    {entryTy' entryTy : Option Ty}
    {bodyEntry' bodyEntry bodyInvariant' bodyInvariant : TCResult}
    {tailEntry' tailEntry tailInvariant' tailInvariant : Unit → TCResult}
    (hw : worldLe w' w)
    (hentry : ∀ t, entryTy = some t →
      ∃ t', entryTy' = some t' ∧ slotLe t' t ∧ tyCov w'.η t' t)
    (hbodyEntry : specLe bodyEntry' bodyEntry)
    (hbodyInvariant : specLe bodyInvariant' bodyInvariant)
    (htailEntry : specLe (tailEntry' ()) (tailEntry ()))
    (htailInvariant : specLe (tailInvariant' ()) (tailInvariant ())) :
    specLe (checkRepeatWhileAux sigs r w' c body rest entryTy'
      bodyEntry' bodyInvariant' tailEntry' tailInvariant')
      (checkRepeatWhileAux sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant) := by
  obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := hw
  cases hσ : w.σ with
  | cons a σ =>
      simp_all [checkRepeatWhileAux]
      exact trivial
  | nil =>
      have hσ' : w'.σ = [] := by
        cases hσs : w'.σ with
        | nil => rfl
        | cons a as => simp [hσs, hσ, stackLe] at hσle
      cases he : entryTy with
      | none =>
          simp_all [checkRepeatWhileAux]
          exact trivial
      | some t =>
          obtain ⟨t', he', hslot, hscov⟩ := hentry t he
          have hnormslot : slotLe (normalizeTy w'.η t') (normalizeTy w.η t) := by
            have hnorm := normalizeTy_slotLe hslot hscov
            have hty : normalizeTy w'.η t = normalizeTy w.η t := by rw [hη]
            rw [hty] at hnorm
            exact hnorm
          have hnormcov : tyCov w'.η (normalizeTy w'.η t') (normalizeTy w.η t) := by
            have hnorm := normalizeTy_cov hscov
            have hty : normalizeTy w'.η t = normalizeTy w.η t := by rw [hη]
            rw [hty] at hnorm
            exact hnorm
          have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
          cases hbool : tmoves (normalizeTy w.η t) [.anyValue .bool] with
          | false =>
              simp_all [checkRepeatWhileAux]
              exact trivial
          | true =>
              have hbool' : tmoves (normalizeTy w'.η t') [.anyValue .bool] = Bool.true :=
                tmoves_trans hnormslot.1 hbool
              simp only [checkRepeatWhileAux, hσ, hσ', he, he', hbool, hbool',
                if_true]
              exact boolBranchTC_specLe
                (fun b hb => tyLe_cov_atoms hnormslot.1 b hb)
                (checkRepeatWhileCore_specLe
                  (entryTy' := some (normalizeTy w'.η t'))
                  (entryTy := some (normalizeTy w.η t))
                  (w' := w') (w := w) (c := c) (body := body) (rest := rest)
                  hworld
                  (fun tq htq => by
                    have htq : normalizeTy w.η t = tq := Option.some.inj htq
                    subst htq
                    exact ⟨normalizeTy w'.η t', rfl, hnormslot⟩)
                  hbodyEntry hbodyInvariant htailEntry htailInvariant)
                htailEntry

theorem stackLe_cons_inv {σ' : List Ty} {t : Ty} {σ : List Ty}
    (h : stackLe σ' (t :: σ)) :
    ∃ a rest, σ' = a :: rest ∧ slotLe a t ∧ stackLe rest σ := by
  cases σ' with
  | nil => simp [stackLe] at h
  | cons a rest => exact ⟨a, rest, rfl, h.1, h.2⟩

theorem stackCov_cons_inv {η : HeapCallableTy} {σ' : List Ty} {t : Ty} {σ : List Ty}
    (h : stackCov η σ' (t :: σ)) :
    ∃ a rest, σ' = a :: rest ∧ tyCov η a t ∧ stackCov η rest σ := by
  cases σ' with
  | nil => simp [stackCov] at h
  | cons a rest => exact ⟨a, rest, rfl, h.1, h.2⟩

theorem checkRepeatTestAux_specLe {sigs : SigTable} {r : Ty}
    {w' w : World} {c : Expr} {body rest : List Instr}
    {ts' ts : Ty}
    {bodyEntry' bodyEntry bodyInvariant' bodyInvariant : TCResult}
    {tailEntry' tailEntry tailInvariant' tailInvariant : Unit → TCResult}
    (hw : worldLe w' w)
    (hmate : ∀ b ∈ ts', ∃ a ∈ ts, tmovesV b a = Bool.true)
    (hbodyEntry : specLe bodyEntry' bodyEntry)
    (hbodyInvariant : specLe bodyInvariant' bodyInvariant)
    (htailEntry : specLe (tailEntry' ()) (tailEntry ()))
    (htailInvariant : specLe (tailInvariant' ()) (tailInvariant ())) :
    specLe (checkRepeatTestAux sigs r w' c body rest ts'
      bodyEntry' bodyInvariant' tailEntry' tailInvariant')
      (checkRepeatTestAux sigs r w c body rest ts
      bodyEntry bodyInvariant tailEntry tailInvariant) := by
  obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := hw
  have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
  cases ht : typeOfE sigs w.Γ c with
  | none =>
      simp only [checkRepeatTestAux, ht, checkRepeatWhileCore]
      exact boolBranchTC_specLe hmate
        (by
          cases w.σ <;> exact trivial)
        htailEntry
  | some t =>
      obtain ⟨t', ht', hslot, hscov⟩ :=
        typeOfE_cov sigs w'.Γ w.Γ c hΓ hcovΓ t ht
      have hnormslot : slotLe (normalizeTy w'.η t') (normalizeTy w.η t) := by
        have hnorm := normalizeTy_slotLe hslot hscov
        have hty : normalizeTy w'.η t = normalizeTy w.η t := by rw [hη]
        rw [hty] at hnorm
        exact hnorm
      simp only [checkRepeatTestAux, ht, ht']
      exact boolBranchTC_specLe hmate
        (checkRepeatWhileCore_specLe
          (entryTy' := some (normalizeTy w'.η t'))
          (entryTy := some (normalizeTy w.η t)) hworld
          (fun tq htq => by
            have htq : normalizeTy w.η t = tq := Option.some.inj htq
            subst htq
            exact ⟨normalizeTy w'.η t', rfl, hnormslot⟩)
          hbodyEntry hbodyInvariant htailEntry htailInvariant)
        htailEntry

theorem checkSeq_kRepeatTest_specLe {sigs : SigTable} {r : Ty}
    {w : World} {c : Expr} {body rest : List Instr}
    {ts : Ty} {σ : List Ty} (hsc : sigParamsClosed sigs)
    (hstack : w.σ = ts :: σ)
    (hbodyEntry : sigParamsClosed sigs → ∀ u : World,
      worldLe u { w with σ := σ } →
        specLe (checkSeq sigs r u body) (checkSeq sigs r { w with σ := σ } body))
    (hbodyInvariant : sigParamsClosed sigs → ∀ u : World,
      worldLe u
        { w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r { w with σ := σ } body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)), σ := σ } →
        specLe (checkSeq sigs r u body)
          (checkSeq sigs r
            { w with Γ := (genericJoinEnv w.η w.Γ
              (match checkSeq sigs r { w with σ := σ } body with
               | .flows fb => fb.falls
               | .reject _ _ => []) (instrsWrites body)), σ := σ } body))
    (hrestEntry : sigParamsClosed sigs → ∀ u : World,
      worldLe u { w with σ := σ } →
        specLe (checkSeq sigs r u rest) (checkSeq sigs r { w with σ := σ } rest))
    (hrestInvariant : sigParamsClosed sigs → ∀ u : World,
      worldLe u
        { w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r { w with σ := σ } body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)), σ := σ } →
        specLe (checkSeq sigs r u rest)
          (checkSeq sigs r
            { w with Γ := (genericJoinEnv w.η w.Γ
              (match checkSeq sigs r { w with σ := σ } body with
               | .flows fb => fb.falls
                | .reject _ _ => []) (instrsWrites body)), σ := σ } rest))
    : ∀ (w' : World), worldLe w' w →
      specLe (checkSeq sigs r w' (.kRepeatTest c body :: rest))
        (checkSeq sigs r w (.kRepeatTest c body :: rest)) := by
  intro w' h
  obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
  rw [hstack] at hσle
  rw [hstack] at hcovσ
  cases hpop : popTy [.anyValue .bool] (ts :: σ) with
  | none =>
      simp only [checkSeq, hstack, hpop]
      exact trivial
  | some successor =>
      cases successor with
      | nil =>
          have hcoarseNil : σ = [] := by
            simp only [popTy] at hpop
            split at hpop
            · injection hpop with _
            · contradiction
          subst hcoarseNil
          obtain ⟨ts', tailR, hσeq, hslot, hrest⟩ :=
            stackLe_cons_inv hσle
          obtain ⟨hnil, hpop'⟩ :=
            popTy_some_nil_cov hslot hrest hpop
          subst hnil
          have hworld0 : worldLe
              { w' with σ := [] } { w with σ := [] } :=
            ⟨hη, hΓ, by simp [stackLe], hcovΓ, by simp [stackCov]⟩
          have wr : World := { w' with σ := [] }
          have wc : World := { w with σ := [] }
          have hentry : ∀ t, typeOfE sigs
              ({ w with σ := [] } : World).Γ c = some t →
            ∃ t', typeOfE sigs ({ w' with σ := [] } : World).Γ c = some t' ∧
              slotLe t' t := by
            intro t ht
            obtain ⟨t', ht', hslotc, -⟩ :=
              typeOfE_cov sigs _ _ c hworld0.2.1 hworld0.2.2.2.1 t ht
            exact ⟨t', ht', hslotc⟩
          have hJ : worldLe
              (⟨w'.η, genericJoinEnv w'.η w'.Γ
                  (match checkSeq sigs r wr body with
                   | .flows fb => fb.falls
                   | .reject _ _ => []) (instrsWrites body),
                []⟩ : World)
              (⟨w.η, genericJoinEnv w.η w.Γ
                  (match checkSeq sigs r wc body with
                   | .flows fb => fb.falls
                   | .reject _ _ => []) (instrsWrites body),
                []⟩ : World) :=
            ⟨hη,
              genericJoinEnv_envLe
                (ws' := match checkSeq sigs r wr body with
                  | .flows fb => fb.falls
                  | .reject _ _ => [])
                (ws := match checkSeq sigs r wc body with
                  | .flows fb => fb.falls
                  | .reject _ _ => []) hΓ,
              hrest,
              genericJoinEnv_envCov
                (ws' := match checkSeq sigs r wr body with
                  | .flows fb => fb.falls
                  | .reject _ _ => [])
                (ws := match checkSeq sigs r wc body with
                  | .flows fb => fb.falls
                  | .reject _ _ => []) hcovΓ,
              by simp [stackCov]⟩
          simp only [checkSeq, hstack, hσeq, hpop, hpop']
          exact checkRepeatTestAux_specLe hworld0
            (tyLe_cov_atoms hslot.1)
            (hbodyEntry hsc _ hworld0) (hbodyInvariant hsc _ hJ)
            (hrestEntry hsc _ hworld0) (hrestInvariant hsc _ hJ)
      | cons one more =>
          simp only [checkSeq, hstack, hpop]
          exact trivial

theorem checkSeq_kRepeatTest_pop_specLe {sigs : SigTable} {r : Ty}
    {w w0 : World} {c : Expr} {body rest : List Instr}
    (hsc : sigParamsClosed sigs)
    (hpop : popTy [.anyValue .bool] w.σ = some [])
    (hw0 : w0 = { w with σ := [] })
    (hbodyEntry : sigParamsClosed sigs → ∀ u : World,
      worldLe u w0 → specLe (checkSeq sigs r u body) (checkSeq sigs r w0 body))
    (hbodyInvariant : sigParamsClosed sigs → ∀ u : World,
      worldLe u { w0 with Γ := (genericJoinEnv w0.η w0.Γ
          (match checkSeq sigs r w0 body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } →
        specLe (checkSeq sigs r u body)
          (checkSeq sigs r { w0 with Γ := (genericJoinEnv w0.η w0.Γ
            (match checkSeq sigs r w0 body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) } body))
    (hrestEntry : sigParamsClosed sigs → ∀ u : World,
      worldLe u w0 → specLe (checkSeq sigs r u rest) (checkSeq sigs r w0 rest))
    (hrestInvariant : sigParamsClosed sigs → ∀ u : World,
      worldLe u { w0 with Γ := (genericJoinEnv w0.η w0.Γ
          (match checkSeq sigs r w0 body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } →
        specLe (checkSeq sigs r u rest)
          (checkSeq sigs r { w0 with Γ := (genericJoinEnv w0.η w0.Γ
            (match checkSeq sigs r w0 body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) } rest))
    : ∀ (w' : World), worldLe w' w →
      specLe (checkSeq sigs r w' (.kRepeatTest c body :: rest))
        (checkSeq sigs r w (.kRepeatTest c body :: rest)) := by
  intro w' h
  cases hstack : w.σ with
  | nil =>
      rw [hstack] at hpop
      simp [popTy] at hpop
  | cons ts tail =>
      rw [hstack] at hpop
      have htail : tail = [] := by
        simp only [popTy] at hpop
        split at hpop
        · injection hpop with _
        · contradiction
      subst htail
      subst hw0
      exact checkSeq_kRepeatTest_specLe hsc hstack
        hbodyEntry hbodyInvariant hrestEntry hrestInvariant w' h

def etaSwap (η' : HeapCallableTy) (w : World) : World := { w with η := η' }

def resEta (η' : HeapCallableTy) : TCResult → TCResult
  | .flows fb => .flows { fb with falls := fb.falls.map (etaSwap η') }
  | .reject st why => .reject st why

theorem resEta_merge (η' : HeapCallableTy) (a b : TCResult) :
    resEta η' (mergeTC a b) = mergeTC (resEta η' a) (resEta η' b) := by
  cases a with
  | reject s w => rfl
  | flows fa =>
      cases b with
      | reject s w => rfl
      | flows fb =>
          simp only [resEta, mergeTC]
          rw [List.map_append]

theorem resEta_noFlows (η' : HeapCallableTy) : resEta η' noFlows = noFlows := rfl

theorem resEta_terminal {η' : HeapCallableTy} {fb : Flows} :
    (terminal { fb with falls := fb.falls.map (etaSwap η') } : Bool)
      = terminal fb := by
  simp only [terminal, List.isEmpty_map]

theorem foldl_resEta (η' : HeapCallableTy) (k' k : World → TCResult) :
    ∀ (ws : Worlds) (acc acc' : TCResult),
      acc' = resEta η' acc → (∀ u ∈ ws, k' u = resEta η' (k u)) →
        ws.foldl (fun a u => mergeTC a (k' u)) acc'
          = resEta η' (ws.foldl (fun a u => mergeTC a (k u)) acc) := by
  intro ws
  induction ws with
  | nil => intro acc acc' hac _; simp only [List.foldl_nil]; rw [hac]
  | cons u ws ih =>
      intro acc acc' hac h
      simp only [List.foldl_cons]
      rw [h u (by simp)]
      refine ih (mergeTC acc (k u)) (mergeTC acc' (resEta η' (k u))) ?_
        (fun v hv => h v (by simp [hv]))
      rw [resEta_merge, hac]

theorem forkTC_resEta (η' : HeapCallableTy) (site : Instr) (ws : Worlds)
    (k' k : World → TCResult)
    (h : ∀ u ∈ ws, k' u = resEta η' (k u)) :
    forkTC site ws k' = resEta η' (forkTC site ws k) := by
  cases ws with
  | nil => rfl
  | cons u ws =>
      simp only [forkTC, List.foldl_cons, List.foldl_nil]
      rw [h u (by simp)]
      rw [foldl_resEta _ _ _ ws (mergeTC noFlows (k u))
        (mergeTC noFlows (resEta η' (k u)))
        (by rw [resEta_merge, resEta_noFlows]) (fun v hv => h v (by simp [hv]))]

theorem step1_eta (sigs : SigTable) (i : Instr) (η' : HeapCallableTy) (w : World) :
    step1 sigs i (etaSwap η' w) = (step1 sigs i w).map (List.map (etaSwap η')) := by
  obtain ⟨wη, wΓ, ws⟩ := w
  cases i with
  | kEval e => rfl
  | kPrim1 p =>
      cases p with
      | pWrapC =>
          cases ws with
          | nil => rfl
          | cons t σ' =>
              cases h : complOnly t with
              | false =>
                  cases h2 : bareSlot t with
                  | none => simp [step1, etaSwap, h, h2]
                  | some x => simp [step1, etaSwap, h, h2, Option.map]
              | true => simp [step1, etaSwap, h, Option.map]
      | pThrowC =>
          cases ws with
          | nil => rfl
          | cons t σ' => simp [step1, etaSwap, Option.map]
      | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion | pPred f b => rfl
      | pIsObj =>
          cases hpt : primTys Prim.pIsObj with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsNotObj =>
          cases hpt : primTys Prim.pIsNotObj with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsNotU =>
          cases hpt : primTys Prim.pIsNotU with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pHasCall =>
          cases hpt : primTys Prim.pHasCall with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pHasCtor =>
          cases hpt : primTys Prim.pHasCtor with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsU =>
          cases hpt : primTys Prim.pIsU with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsTrue =>
          cases hpt : primTys Prim.pIsTrue with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsFalse =>
          cases hpt : primTys Prim.pIsFalse with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pNullOrUnd =>
          cases hpt : primTys Prim.pNullOrUnd with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsNull =>
          cases hpt : primTys Prim.pIsNull with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsType ty =>
          cases hpt : primTys (Prim.pIsType ty) with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pHasField nm2 =>
          cases hpt : primTys (Prim.pHasField nm2) with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pIsStr sv =>
          cases hpt : primTys (Prim.pIsStr sv) with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
      | pDescField nm2 =>
          cases hpt : primTys (Prim.pDescField nm2) with
          | none => simp [primTys] at hpt
          | some tt =>
              obtain ⟨tin, tout⟩ := tt
              cases h : popTy anyT ws with
              | none => simp [step1, etaSwap, primTys, hpt, h]
              | some σ'' => simp [step1, etaSwap, primTys, hpt, h, Option.map]
  | kCall f n =>
      cases hf : sigFind sigs f with
      | none => simp [step1, etaSwap, hf]
      | some pr =>
          obtain ⟨ps, retj⟩ := pr
          cases hb : ((ps.length == n) || (ps.length == n + 1)) with
          | false => simp [step1, etaSwap, hf, hb]
          | true =>
              cases h : popArgs
                  (if ps.length = n then ps else ps.take n) ws with
              | false => simp [step1, etaSwap, hf, hb, h]
              | true => simp [step1, etaSwap, hf, hb, h, Option.map]
  | kSet x =>
      cases ws with
      | nil => simp [step1, etaSwap]
      | cons t σ' => simp [step1, etaSwap, Option.map]
  | kPop =>
      cases ws with
      | nil => simp [step1, etaSwap]
      | cons t σ' => simp [step1, etaSwap, Option.map]
  | kTest =>
      cases ws with
      | nil => simp [step1, etaSwap]
      | cons t σ' =>
          cases h : complOnly t with
          | false => simp [step1, etaSwap, h]
          | true =>
              cases hn : complNormals t with
              | nil =>
                  cases ht : complHasThrow t with
                  | false => simp [step1, etaSwap, h, hn, ht]
                  | true =>
                      simp [step1, etaSwap, h, hn, ht, Option.map, List.map]
              | cons n ns =>
                  cases ht : complHasThrow t with
                  | false =>
                      simp only [step1, etaSwap]
                      rw [hn]
                      simp [h, ht, Option.map, List.map, etaSwap]
                  | true =>
                      simp [step1, etaSwap, h, hn, ht, Option.map, List.map]
  | kUnwrap =>
      cases ws with
      | nil => simp [step1, etaSwap]
      | cons t σ' =>
          cases h : unwrapSlot t with
          | none => simp [step1, etaSwap, h]
          | some ps => simp [step1, etaSwap, h, Option.map]
  | kIMeth nm n =>
      cases hb : mopArity nm == some n with
      | false => simp [step1, etaSwap, hb]
      | true =>
          cases h1 : popTyN n anyT ws with
          | none => simp [step1, etaSwap, hb, h1]
          | some σ' =>
              cases h2 : popAObj σ' with
              | none => simp [step1, etaSwap, hb, h1, h2]
              | some σ'' =>
                  simp [step1, etaSwap, hb, h1, h2, Option.map]
  | kMkList n =>
      cases h : popTyN n anyT ws with
      | none => simp [step1, etaSwap, h]
      | some σ' => simp [step1, etaSwap, h, Option.map]
  | kNewSlot sn =>
      cases hsn : slotOfName sn with
      | none => simp [step1, etaSwap, hsn]
      | some ord =>
          cases h : popTy anyT ws with
          | none => simp [step1, etaSwap, hsn, h]
          | some σ' => simp [step1, etaSwap, hsn, h, Option.map]
  | kTestVar x p | kRet | kIte t e | kAssert | kRepeatWhile c body
  | kRepeatTest c body | kForStart x body | kForBody x vs body =>
      simp [step1, etaSwap, Option.map]

/-- The fall worlds of a verdict. -/
def fallsOf : TCResult → Worlds
  | .flows fb => fb.falls
  | _ => []

/-- mergeTC preserves the falls' eta. -/
theorem mergeTC_falls_eta {X : HeapCallableTy} (a b : TCResult)
    (ha : ∀ v ∈ fallsOf a, v.η = X) (hb : ∀ v ∈ fallsOf b, v.η = X) :
    ∀ v ∈ fallsOf (mergeTC a b), v.η = X := by
  cases a with
  | reject s why => intro v hv; exact absurd hv (by simp [fallsOf, mergeTC])
  | flows fa =>
      cases b with
      | reject s why => intro v hv; exact absurd hv (by simp [fallsOf, mergeTC])
      | flows fb =>
          intro v hv
          simp only [mergeTC, fallsOf] at hv
          rcases List.mem_append.mp hv with h | h
          · exact ha v h
          · exact hb v h

/-- The fork-fold preserves the falls' eta. -/
theorem foldl_mergeTC_falls_eta {X : HeapCallableTy} {α : Type}
    (ws : List α) (f : α → TCResult) (seed : TCResult)
    (hseed : ∀ v ∈ fallsOf seed, v.η = X)
    (hf : ∀ a ∈ ws, ∀ v ∈ fallsOf (f a), v.η = X) :
    ∀ v ∈ fallsOf (ws.foldl (fun acc a => mergeTC acc (f a)) seed), v.η = X := by
  induction ws generalizing seed with
  | nil => intro v hv; exact hseed v hv
  | cons a ws' ih =>
      intro v hv
      refine ih (mergeTC seed (f a)) ?_ ?_ v hv
      · exact mergeTC_falls_eta seed (f a) hseed (hf a (List.mem_cons_self ..))
      · intro b hb
        exact hf b (List.mem_cons.mpr (Or.inr hb))

/-- forkTC preserves the falls' eta (the seeded fold; the empty fork
    rejects — vacuous). -/
theorem forkTC_falls_eta {X : HeapCallableTy} (site : Instr) (ws : Worlds)
    (k : World → TCResult)
    (hw : ∀ u ∈ ws, u.η = X)
    (hk : ∀ u ∈ ws, ∀ v ∈ fallsOf (k u), v.η = X) :
    ∀ v ∈ fallsOf (forkTC site ws k), v.η = X := by
  cases ws with
  | nil => intro v hv; exact absurd hv (by simp [fallsOf, forkTC])
  | cons u ws' =>
      intro v hv
      have := foldl_mergeTC_falls_eta (u :: ws') (fun u' => k u') noFlows
        (by intro v hv; exact absurd hv (by simp [fallsOf, noFlows]))
        (fun a ha => by
          rcases List.mem_cons.mp ha with h | h
          · subst h; exact hk a (List.mem_cons_self ..)
          · exact hk a (List.mem_cons.mpr (Or.inr h))) v hv
      exact this

/-- step1's worlds share the input world's eta — via step1_eta
    itself (etaSwap w.eta w = w by structure eta, so the mapped
    membership forces each world to be an etaSwap at w.eta). -/
theorem step1_worlds_eta (sigs : SigTable) (i : Instr) (w : World) :
    ∀ u ∈ (step1 sigs i w).getD [], u.η = w.η := by
  intro u hu
  have hmap : (step1 sigs i (etaSwap w.η w)) =
      (step1 sigs i w).map (List.map (etaSwap w.η)) := step1_eta sigs i w.η w
  have hw : etaSwap w.η w = w := by
    unfold etaSwap
    cases w with
    | mk eta Γ σ => rfl
  rw [hw] at hmap
  cases hstep : step1 sigs i w with
  | none =>
      rw [hstep] at hu
      exact absurd hu (by simp)
  | some ws =>
      rw [hstep] at hmap hu
      have hws : ws = List.map (etaSwap w.η) ws :=
        Option.some.inj (hmap : some ws = some (List.map (etaSwap w.η) ws))
      have hu' : u ∈ List.map (etaSwap w.η) ws := hws ▸ hu
      rcases List.mem_map.mp hu' with ⟨u₀, _, huu⟩
      rw [← huu]
      rfl

/-- split1's worlds share the input world's eta. -/
theorem split1_worlds_eta (x : «String») (T : Ty) (w : World) :
    ∀ u ∈ split1 x T w, u.η = w.η := by
  intro u hu
  unfold split1 at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      rcases List.mem_append.mp hu with h | h
      · cases hm : meetTy S T with
        | nil => rw [hm] at h; exact absurd h (by simp)
        | cons a as =>
            rw [hm] at h
            rcases List.mem_cons.mp h with heq | htl
            · subst heq; rfl
            · exact absurd htl (by simp)
      · cases hm : removeTy S T with
        | nil => rw [hm] at h; exact absurd h (by simp)
        | cons a as =>
            rw [hm] at h
            rcases List.mem_cons.mp h with heq | htl
            · subst heq; rfl
            · exact absurd htl (by simp)

/-- splitP1's worlds share the input world's eta. -/
theorem splitP1_worlds_eta (x : «String») (dec : VTy → Bool) (w : World) :
    ∀ u ∈ splitP1 x dec w, u.η = w.η := by
  intro u hu
  unfold splitP1 at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      rcases List.mem_flatMap.mp hu with ⟨a, _, hmem⟩
      simp only [splitP1At] at hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · subst heq; rfl
      · exact absurd htl (by simp)

/-- splitP1Und's worlds share the input world's eta. -/
theorem splitP1Und_worlds_eta (x : «String») (b : Bool) (dec : VTy → Bool)
    (w : World) : ∀ u ∈ splitP1Und x b dec w, u.η = w.η := by
  intro u hu
  unfold splitP1Und at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      rcases List.mem_flatMap.mp hu with ⟨a, _, hmem⟩
      cases a with
      | anyValue c =>
          cases c with
          | desc =>
              simp only [] at hmem
              rcases List.mem_cons.mp hmem with heq | htl
              · subst heq; rfl
              · rcases List.mem_singleton.mp htl with rfl; rfl
          | _ =>
              simp only [splitP1At] at hmem
              rcases List.mem_cons.mp hmem with heq | htl
              · subst heq; rfl
              · exact absurd htl (by simp)
      | isValue _ | complN _ | complT | desc _ | notPresent =>
          simp only [splitP1At] at hmem
          rcases List.mem_cons.mp hmem with heq | htl
          · subst heq; rfl
          · exact absurd htl (by simp)

/- ## The world/falls/result congruences (the domination layer's
    relational congruence). The naive result-equality at congruent
    worlds is FALSE (the nil case's falls embed the world itself);
    the correct statement is the pointwise fall congruence: the
    verdicts agree and the falls are elementwise worldCongruent. -/

/-- World congruence: same eta, same stack, lookup-agreeing Γ. -/
def worldCongr (w1 w2 : World) : Prop :=
  w1.η = w2.η ∧ w1.σ = w2.σ ∧ ∀ (x : «String»), tyLookup w1.Γ x = tyLookup w2.Γ x

/-- Pointwise fall-list congruence. -/
def fallsCongr : Worlds → Worlds → Prop
  | [], [] => True
  | u1 :: fs1, u2 :: fs2 => worldCongr u1 u2 ∧ fallsCongr fs1 fs2
  | _, _ => False

/-- Result congruence: the verdicts agree and the falls' congruence. -/
def resCongr (res1 res2 : TCResult) : Prop :=
  match res1, res2 with
  | TCResult.flows f1, TCResult.flows f2 => fallsCongr f1.falls f2.falls
  | TCResult.reject _ _, TCResult.reject _ _ => True
  | _, _ => False

theorem worldCongr_refl (w : World) : worldCongr w w :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem fallsCongr_refl : ∀ (fs : Worlds), fallsCongr fs fs
  | [] => True.intro
  | u :: fs => ⟨worldCongr_refl u, fallsCongr_refl fs⟩

theorem fallsCongr_append : ∀ {fs1 fs1' : Worlds},
    fallsCongr fs1 fs1' → ∀ {fs2 fs2' : Worlds},
    fallsCongr fs2 fs2' → fallsCongr (fs1 ++ fs2) (fs1' ++ fs2') := by
  intro fs1
  induction fs1 with
  | nil =>
      intro fs1' h1
      cases fs1' with
      | nil => intro fs2 fs2' h2; exact h2
      | cons u fs => exact absurd h1 (by simp [fallsCongr])
  | cons u fs ih =>
      intro fs1' h1
      cases fs1' with
      | nil => exact absurd h1 (by simp [fallsCongr])
      | cons u' fs' =>
          obtain ⟨hu, hfs⟩ := h1
          intro fs2 fs2' h2
          exact ⟨hu, ih hfs h2⟩

theorem mergeTC_resCongr {a1 a2 b1 b2 : TCResult}
    (ha : resCongr a1 a2) (hb : resCongr b1 b2) :
    resCongr (mergeTC a1 b1) (mergeTC a2 b2) := by
  cases a1 with
  | reject s w =>
      cases a2 with
      | reject s' w' => exact True.intro
      | flows f2 => exact absurd ha (by simp [resCongr])
  | flows f1 =>
      cases a2 with
      | reject s' w' => exact absurd ha (by simp [resCongr])
      | flows f2 =>
          cases b1 with
          | reject s w =>
              cases b2 with
              | reject s' w' => exact True.intro
              | flows f2' => exact absurd hb (by simp [resCongr])
          | flows g1 =>
              cases b2 with
              | reject s' w' => exact absurd hb (by simp [resCongr])
              | flows g2 =>
                  show fallsCongr (f1.falls ++ g1.falls) (f2.falls ++ g2.falls)
                  exact fallsCongr_append ha hb

/-- The collected per-variable bindings (what the join's gen part
    reads) agree under fallsCongr. -/
def collectsAt (x : «String») (ws : Worlds) : List Ty :=
  ws.flatMap (fun u =>
    match tyLookup u.Γ x with
    | some t => [t]
    | none => [])

theorem fallsCongr_collects : ∀ {fs1 fs2 : Worlds},
    fallsCongr fs1 fs2 → ∀ (x : «String»),
    collectsAt x fs1 = collectsAt x fs2 := by
  intro fs1
  induction fs1 with
  | nil =>
      intro fs2 h
      cases fs2 with
      | nil => intro x; rfl
      | cons u fs => exact absurd h (by simp [fallsCongr])
  | cons u fs ih =>
      intro fs2 h
      cases fs2 with
      | nil => exact absurd h (by simp [fallsCongr])
      | cons u' fs' =>
          obtain ⟨⟨hη, hσ, hΓ⟩, hfs⟩ := h
          intro x
          show (match tyLookup u.Γ x with
                | some t => [t]
                | none => []) ++ collectsAt x fs
              = (match tyLookup u'.Γ x with
                | some t => [t]
                | none => []) ++ collectsAt x fs'
          rw [hΓ x, ih hfs x]

/-- markThrow preserves resCongr (it only filters the falls by
    the throw-freeness of the expression's constants — a Γ-free
    predicate). -/
theorem markThrow_resCongr {sigs : SigTable} {ex : Expr} {a1 a2 : TCResult}
    (h : resCongr a1 a2) : resCongr (markThrow sigs ex a1) (markThrow sigs ex a2) := by
  unfold markThrow
  cases a1 with
  | reject s w =>
      cases a2 with
      | reject s' w' => exact True.intro
      | flows f2 => exact absurd h (by simp [resCongr])
  | flows f1 =>
      cases a2 with
      | reject s' w' => exact absurd h (by simp [resCongr])
      | flows f2 => exact h

/-- markDebt preserves resCongr (it only touches assumes). -/
theorem markDebt_resCongr {why : «String»} {a1 a2 : TCResult}
    (h : resCongr a1 a2) : resCongr (markDebt why a1) (markDebt why a2) := by
  unfold markDebt
  cases a1 with
  | reject s w =>
      cases a2 with
      | reject s' w' => exact True.intro
      | flows f2 => exact absurd h (by simp [resCongr])
  | flows f1 =>
      cases a2 with
      | reject s' w' => exact absurd h (by simp [resCongr])
      | flows f2 => exact h

/-- Congruence is preserved by binding updates. -/
theorem worldCongr_bind (x : «String») (t : Ty) {w1 w2 : World}
    (h : worldCongr w1 w2) :
    worldCongr { w1 with Γ := (x, t) :: w1.Γ } { w2 with Γ := (x, t) :: w2.Γ } := by
  obtain ⟨hη, hσ, hΓ⟩ := h
  refine ⟨hη, hσ, ?_⟩
  intro y
  show tyLookup ((x, t) :: w1.Γ) y = tyLookup ((x, t) :: w2.Γ) y
  simp only [tyLookup]
  cases hxy : x == y with
  | true => rfl
  | false => exact hΓ y

/-- flatMap congruence: pointwise-congruent images give congruent
    concatenations. -/
theorem fallsCongr_flatMap : ∀ {l : List VTy} {f1 f2 : VTy → Worlds},
    (∀ a, fallsCongr (f1 a) (f2 a)) → fallsCongr (l.flatMap f1) (l.flatMap f2) := by
  intro l
  induction l with
  | nil => intro f1 f2 _; exact True.intro
  | cons a l ih =>
      intro f1 f2 h
      exact fallsCongr_append (h a) (ih h)

/-- split1's congruence: the split sites read tyLookup only. -/
theorem split1_congr {x : «String»} {T : Ty} {w1 w2 : World}
    (h : worldCongr w1 w2) :
    fallsCongr (split1 x T w1) (split1 x T w2) := by
  obtain ⟨hη, hσ, hΓ⟩ := h
  unfold split1
  rw [hΓ x]
  cases hL : tyLookup w2.Γ x with
  | none => exact True.intro
  | some S =>
      dsimp only
      have hb : worldCongr
          { η := w1.η, Γ := (x, meetTy S T) :: w1.Γ,
            σ := [.isValue (.boolean Bool.true)] :: w1.σ }
          { η := w2.η, Γ := (x, meetTy S T) :: w2.Γ,
            σ := [.isValue (.boolean Bool.true)] :: w2.σ } := by
        refine ⟨hη, ?_, worldCongr_bind x _ ⟨hη, hσ, hΓ⟩ |>.2.2⟩
        rw [show w1.σ = w2.σ from hσ]
      have hf : worldCongr
          { η := w1.η, Γ := (x, removeTy S T) :: w1.Γ,
            σ := [.isValue (.boolean Bool.false)] :: w1.σ }
          { η := w2.η, Γ := (x, removeTy S T) :: w2.Γ,
            σ := [.isValue (.boolean Bool.false)] :: w2.σ } := by
        refine ⟨hη, ?_, worldCongr_bind x _ ⟨hη, hσ, hΓ⟩ |>.2.2⟩
        rw [show w1.σ = w2.σ from hσ]
      cases hm : meetTy S T with
      | nil =>
          cases hr : removeTy S T with
          | nil => exact True.intro
          | cons a as =>
              rw [hr] at hf
              exact ⟨hf, True.intro⟩
      | cons a as =>
          rw [hm] at hb
          cases hr : removeTy S T with
          | nil => exact ⟨hb, True.intro⟩
          | cons b bs =>
              rw [hr] at hf
              exact ⟨hb, ⟨hf, True.intro⟩⟩

/-- splitP1At's congruence. -/
theorem splitP1At_congr {x : «String»} {dec : VTy → Bool} {w1 w2 : World}
    (h : worldCongr w1 w2) (a : VTy) :
    fallsCongr (splitP1At x dec w1 a) (splitP1At x dec w2 a) := by
  refine ⟨?_, True.intro⟩
  refine ⟨h.1, ?_, worldCongr_bind x [a] h |>.2.2⟩
  rw [show w1.σ = w2.σ from h.2.1]

/-- splitP1's congruence. -/
theorem splitP1_congr {x : «String»} {dec : VTy → Bool} {w1 w2 : World}
    (h : worldCongr w1 w2) :
    fallsCongr (splitP1 x dec w1) (splitP1 x dec w2) := by
  obtain ⟨hη, hσ, hΓ⟩ := h
  unfold splitP1
  rw [hΓ x]
  cases hL : tyLookup w2.Γ x with
  | none => exact True.intro
  | some S => exact fallsCongr_flatMap (fun a => splitP1At_congr ⟨hη, hσ, hΓ⟩ a)

/-- splitP1Und's congruence (the any-desc atoms spawn both verdict
    worlds with the SAME atom — congruent updates). -/
theorem splitP1Und_congr {x : «String»} {b : Bool} {dec : VTy → Bool}
    {w1 w2 : World} (h : worldCongr w1 w2) :
    fallsCongr (splitP1Und x b dec w1) (splitP1Und x b dec w2) := by
  obtain ⟨hη, hσ, hΓ⟩ := h
  unfold splitP1Und
  rw [hΓ x]
  cases hL : tyLookup w2.Γ x with
  | none => exact True.intro
  | some S =>
      refine fallsCongr_flatMap ?_
      intro a
      cases a with
      | anyValue cc =>
          cases cc with
          | desc =>
              refine ⟨?_, ⟨?_, True.intro⟩⟩
              · refine ⟨hη, ?_, worldCongr_bind x _ ⟨hη, hσ, hΓ⟩ |>.2.2⟩
                rw [show w1.σ = w2.σ from hσ]
              · refine ⟨hη, ?_, worldCongr_bind x _ ⟨hη, hσ, hΓ⟩ |>.2.2⟩
                rw [show w1.σ = w2.σ from hσ]
          | undef | null | bool | num | str | list | obj _ =>
              exact splitP1At_congr ⟨hη, hσ, hΓ⟩ _
      | isValue _ | complN _ | complT | desc _ | notPresent =>
          exact splitP1At_congr ⟨hη, hσ, hΓ⟩ _

/-- forkTC's congruence: the fork fold over congruent world lists. -/
theorem forkTC_congr {site : Instr} {ws1 ws2 : Worlds} {k1 k2 : World → TCResult}
    (hws : fallsCongr ws1 ws2)
    (hk : ∀ {u1 u2 : World}, worldCongr u1 u2 → resCongr (k1 u1) (k2 u2)) :
    resCongr (forkTC site ws1 k1) (forkTC site ws2 k2) := by
  unfold forkTC
  cases ws1 with
  | nil =>
      cases ws2 with
      | nil => exact True.intro
      | cons u fs => exact absurd hws (by simp [fallsCongr])
  | cons u fs =>
      cases ws2 with
      | nil => exact absurd hws (by simp [fallsCongr])
      | cons u' fs' =>
          have key : ∀ (l1 l2 : Worlds), fallsCongr l1 l2 →
              ∀ (acc1 acc2 : TCResult), resCongr acc1 acc2 →
              resCongr (l1.foldl (fun acc u => mergeTC acc (k1 u)) acc1)
                (l2.foldl (fun acc u => mergeTC acc (k2 u)) acc2) := by
            intro l1
            induction l1 with
            | nil =>
                intro l2 hl acc1 acc2 hacc
                cases l2 with
                | nil => exact hacc
                | cons u' fs' => exact absurd hl (by simp [fallsCongr])
            | cons u l ih =>
                intro l2 hl acc1 acc2 hacc
                cases l2 with
                | nil => exact absurd hl (by simp [fallsCongr])
                | cons u' l' =>
                    obtain ⟨hu', hrest⟩ := hl
                    exact ih l' hrest (mergeTC acc1 (k1 u)) (mergeTC acc2 (k2 u'))
                      (mergeTC_resCongr hacc (hk hu'))
          exact key (u :: fs) (u' :: fs') hws noFlows noFlows True.intro

/-- The fold over congruent fall lists (checkForList's cons case):
    pointwise-congruent worlds and a world-congruence-respecting
    function give congruent folds. -/
theorem foldl_mergeTC_fallsCongr : ∀ (fs1 fs2 : Worlds),
    fallsCongr fs1 fs2 → ∀ (k : World → TCResult),
    (∀ u1 u2, worldCongr u1 u2 → resCongr (k u1) (k u2)) →
    ∀ acc1 acc2, resCongr acc1 acc2 →
    resCongr (fs1.foldl (fun acc u => mergeTC acc (k u)) acc1)
      (fs2.foldl (fun acc u => mergeTC acc (k u)) acc2) := by
  intro fs1
  induction fs1 with
  | nil =>
      intro fs2 h
      cases fs2 with
      | nil => intro _ _ _ _ hacc; exact hacc
      | cons u fs => exact absurd h (by simp [fallsCongr])
  | cons u fs ih =>
      intro fs2 h k hk acc1 acc2 hacc
      cases fs2 with
      | nil => exact absurd h (by simp [fallsCongr])
      | cons u' fs' =>
          obtain ⟨hu, hfs⟩ := h
          exact ih fs' hfs k hk (mergeTC acc1 (k u)) (mergeTC acc2 (k u'))
            (mergeTC_resCongr hacc (hk u u' hu))

theorem resCongr_refl (res : TCResult) : resCongr res res := by
  cases res with
  | reject s why => exact True.intro
  | flows f => exact fallsCongr_refl f.falls

theorem foldl_mergeTC_resCongr {a : Type} (ws : List a) (f1 f2 : a → TCResult)
    (seed : TCResult)
    (hf : ∀ x ∈ ws, resCongr (f1 x) (f2 x)) :
    resCongr (ws.foldl (fun acc x => mergeTC acc (f1 x)) seed)
      (ws.foldl (fun acc x => mergeTC acc (f2 x)) seed) := by
  have key : ∀ (l : List a), (∀ x ∈ l, resCongr (f1 x) (f2 x)) →
      ∀ acc1 acc2 : TCResult, resCongr acc1 acc2 →
        resCongr (l.foldl (fun acc x => mergeTC acc (f1 x)) acc1)
          (l.foldl (fun acc x => mergeTC acc (f2 x)) acc2) := by
    intro l
    induction l with
    | nil => intro _ acc1 acc2 hacc; exact hacc
    | cons x l' ih =>
        intro hall acc1 acc2 hacc
        exact ih (fun y hy => hall y (List.mem_cons.mpr (Or.inr hy)))
          (mergeTC acc1 (f1 x)) (mergeTC acc2 (f2 x))
          (mergeTC_resCongr hacc (hall x (List.mem_cons_self ..)))
  exact key ws hf seed seed (resCongr_refl seed)

/-- The eta-preserving sigma-update's world congruence. -/
theorem worldCongr_sigma_update {w1 w2 : World} (hc : worldCongr w1 w2)
    (s : List Ty) :
    worldCongr { w1 with σ := s } { w2 with σ := s } :=
  ⟨hc.1, rfl, hc.2.2⟩

/-- The sigma-push congruence (the kEval test arms). -/
theorem worldCongr_push {w1 w2 : World} (hc : worldCongr w1 w2) (t : Ty) :
    worldCongr { w1 with σ := t :: w1.σ } { w2 with σ := t :: w2.σ } :=
  ⟨hc.1, by rw [hc.2.1], hc.2.2⟩

/-- The sigma-push congruence with eta-dependent slot types. -/
theorem worldCongr_push_eta {w1 w2 : World} (hc : worldCongr w1 w2) {t1 t2 : Ty}
    (ht : t1 = t2) :
    worldCongr { w1 with σ := t1 :: w1.σ } { w2 with σ := t2 :: w2.σ } :=
  ⟨hc.1, by rw [ht, hc.2.1], hc.2.2⟩

def optWorldsCongr (o1 o2 : Option Worlds) : Prop :=
  match o1, o2 with
  | some ws1, some ws2 => fallsCongr ws1 ws2
  | none, none => True
  | _, _ => False

/-- step1's congruence: the machine step reads only the stack (and
    kSet's binding update is congruent). -/
theorem step1_congr {sigs : SigTable} {i : Instr} {w1 w2 : World}
    (h : worldCongr w1 w2) :
    optWorldsCongr (step1 sigs i w1) (step1 sigs i w2) := by
  obtain ⟨hη, hσ, hΓ⟩ := h
  cases i with
  | kSet x =>
      simp only [step1]
      rw [hσ]
      cases hσ' : w2.σ with
      | nil => exact True.intro
      | cons t σ' =>
          simp only
          exact ⟨⟨hη, rfl, (worldCongr_bind x t ⟨hη, hσ, hΓ⟩).2.2⟩, True.intro⟩
  | kPop =>
      simp only [step1]
      rw [hσ]
      cases hσ' : w2.σ with
      | nil => exact True.intro
      | cons t σ' => simp only; exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
  | kCall f n =>
      simp only [step1]
      rw [hσ]
      cases hsig : sigFind sigs f with
      | none => exact True.intro
      | some pr =>
          obtain ⟨ps, retj⟩ := pr
          simp only
          cases hl : ps.length == n || (ps.length == n + 1) with
          | false => exact True.intro
          | true =>
              simp only
              cases hpop : popArgs (if ps.length == n then ps else ps.take n) w2.σ with
              | false => exact True.intro
              | true =>
                  simp only
                  exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
  | kTest =>
      simp only [step1]
      rw [hσ]
      cases hσ' : w2.σ with
      | nil => exact True.intro
      | cons t σ' =>
          simp only
          cases hco : complOnly t with
          | false => exact True.intro
          | true =>
              simp only
              cases hn : complNormals t with
              | nil =>
                  cases hth : complHasThrow t with
                  | false => exact True.intro
                  | true =>
                      simp only
                      exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
              | cons a as =>
                  simp only
                  cases hth : complHasThrow t with
                  | false =>
                      simp only
                      exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
                  | true =>
                      simp only
                      exact ⟨⟨hη, rfl, hΓ⟩, ⟨⟨hη, rfl, hΓ⟩, True.intro⟩⟩
  | kUnwrap =>
      simp only [step1]
      rw [hσ]
      cases hσ' : w2.σ with
      | nil => exact True.intro
      | cons t σ' =>
          simp only
          cases hu : unwrapSlot t with
          | none => exact True.intro
          | some ps => exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
  | kIMeth nm n =>
      simp only [step1]
      rw [hσ]
      cases hm : mopArity nm == some n with
      | false => exact True.intro
      | true =>
          simp only
          cases hpop : popTyN n anyT w2.σ with
          | none => exact True.intro
          | some σ₁ =>
              simp only
              cases hpop2 : popAObj σ₁ with
              | none => exact True.intro
              | some σ₂ => exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
  | kMkList n =>
      simp only [step1]
      rw [hσ]
      cases hpop : popTyN n anyT w2.σ with
      | none => exact True.intro
      | some σ₁ => simp only; exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
  | kNewSlot sn =>
      simp only [step1]
      rw [hσ]
      cases hslot : slotOfName sn with
      | none => exact True.intro
      | some s =>
          simp only
          cases hpop : popTy anyT w2.σ with
          | none => exact True.intro
          | some σ₁ => exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
  | kPrim1 p =>
      cases hp : p with
      | pWrapC =>
          simp only [step1]
          rw [hσ]
          cases hσ' : w2.σ with
          | nil => exact True.intro
          | cons t σ' =>
              simp only
              cases hco : complOnly t with
              | true => exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
              | false =>
                  cases hb : bareSlot t with
                  | none => exact True.intro
                  | some wt => exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
      | pThrowC =>
          simp only [step1]
          rw [hσ]
          cases hσ' : w2.σ with
          | nil => exact True.intro
          | cons t σ' => simp only; exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
      | pIsObj | pIsNotObj | pIsNotU | pHasCall | pHasCtor | pIsU
      | pIsTrue | pIsFalse | pNullOrUnd | pIsNull | pIsType _
      | pHasField _ | pDescField _ | pIsStr _ | pPred _ _
      | pIsNormalC | pIsCompletion | pIsThrowC | pUnwrapC =>
          simp only [step1]
          rw [hσ]
          try split
          try split
          all_goals first
            | exact True.intro
            | exact ⟨⟨hη, rfl, hΓ⟩, True.intro⟩
            | exact ⟨⟨hη, hσ, hΓ⟩, True.intro⟩

  | kRet | kIte _ _ | kEval _ | kTestVar _ _ | kRepeatWhile _ _
  | kRepeatTest _ _ | kForStart _ _ | kForBody _ _ _ | kAssert =>
      simp only [step1]
      exact ⟨⟨hη, hσ, hΓ⟩, True.intro⟩

/-- The step1-congruence bridge: both steps answer with lists, and
    the lists are fallsCongruent. -/
theorem fallsCongr_of_step1_congr {sigs : SigTable} {i : Instr} {w1 w2 : World}
    {ws1 ws2 : Worlds} (hc : worldCongr w1 w2)
    (h1 : step1 sigs i w1 = some ws1) (h2 : step1 sigs i w2 = some ws2) :
    fallsCongr ws1 ws2 := by
  have h : optWorldsCongr (step1 sigs i w1) (step1 sigs i w2) := step1_congr hc
  rw [h1, h2] at h
  exact h
/- ## THE WORLDS-FIXED INVARIANT (the checker's worlds' atoms are
    normalize-fixed).

    The machine's worlds are fixed by construction (frameWorld
    normalizes); the checker preserves it: the pushes are
    normalizeTy'd, the meets/removes/splits preserve fixedness,
    the kSets bind σ-slots whose atoms are fixed, and the joins'
    generalizations are fixed (genAtom_fixed). This is one of the
    two falls'-binding invariants the join-above-fall bridge needs. -/

/-- A world's Γ- and σ-binding atoms are all normalize-fixed. -/
def WorldAtomsFixed (η : HeapCallableTy) (w : World) : Prop :=
  (∀ (x : «String») (t : Ty), tyLookup w.Γ x = some t →
      ∀ a ∈ t, normalizeAtom η a = a)
  ∧ (∀ t ∈ w.σ, ∀ a ∈ t, normalizeAtom η a = a)

/-- The stack-tail world stays fixed: the σ-component of fixedness
    is downward-closed under stack tails (the popped head's atoms
    are simply dropped). -/
theorem worlds_fixed_tail {η : HeapCallableTy} {w : World} {ts : Ty}
    {σ' : List Ty} (hfix : WorldAtomsFixed η w) (hσ : w.σ = ts :: σ') :
    WorldAtomsFixed η { w with σ := σ' } := by
  obtain ⟨hΓ, hσf⟩ := hfix
  refine ⟨hΓ, ?_⟩
  intro t ht
  exact hσf t (by rw [hσ]; exact List.mem_cons_of_mem _ ht)

/-- mergeTC preserves the falls' worlds-fixedness. -/
theorem mergeTC_worlds_fixed {η : HeapCallableTy} (a b : TCResult)
    (ha : ∀ v ∈ fallsOf a, WorldAtomsFixed η v)
    (hb : ∀ v ∈ fallsOf b, WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (mergeTC a b), WorldAtomsFixed η v := by
  cases a with
  | reject s why => intro v hv; exact absurd hv (by simp [fallsOf, mergeTC])
  | flows fa =>
      cases b with
      | reject s why => intro v hv; exact absurd hv (by simp [fallsOf, mergeTC])
      | flows fb =>
          intro v hv
          simp only [mergeTC, fallsOf, List.mem_append] at hv
          rcases hv with h | h
          · exact ha v h
          · exact hb v h

/-- The seeded fork-fold preserves the falls' worlds-fixedness. -/
theorem foldl_mergeTC_worlds_fixed {η : HeapCallableTy} {α : Type}
    (ws : List α) (f : α → TCResult) (seed : TCResult)
    (hseed : ∀ v ∈ fallsOf seed, WorldAtomsFixed η v)
    (hf : ∀ a ∈ ws, ∀ v ∈ fallsOf (f a), WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (ws.foldl (fun acc a => mergeTC acc (f a)) seed),
      WorldAtomsFixed η v := by
  induction ws generalizing seed with
  | nil => intro v hv; exact hseed v hv
  | cons a ws' ih =>
      intro v hv
      refine ih (mergeTC seed (f a)) ?_ ?_ v hv
      · exact mergeTC_worlds_fixed seed (f a) hseed
          (hf a (List.mem_cons_self ..))
      · intro b hb
        exact hf b (List.mem_cons.mpr (Or.inr hb))

/-- markThrow preserves the worlds' fixedness. -/
theorem markThrow_worlds_fixed {η : HeapCallableTy} (sigs : SigTable)
    (ex : Expr) (res : TCResult)
    (h : ∀ u ∈ fallsOf res, WorldAtomsFixed η u) :
    ∀ u ∈ fallsOf (markThrow sigs ex res), WorldAtomsFixed η u := by
  unfold markThrow
  cases res with
  | reject s why => intro u hu; exact absurd hu (by simp [fallsOf])
  | flows fr => exact h

/-- forkTC preserves the worlds' fixedness. -/
theorem fork_worlds_fixed {η : HeapCallableTy} (site : Instr)
    (ws : Worlds) (k : World → TCResult)
    (h : ∀ u ∈ ws, ∀ v ∈ fallsOf (k u), WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (forkTC site ws k), WorldAtomsFixed η v := by
  cases ws with
  | nil => intro v hv; exact absurd hv (by simp [fallsOf, forkTC])
  | cons u ws' =>
      intro v hv
      exact foldl_mergeTC_worlds_fixed (u :: ws') (fun u' => k u') noFlows
        (by intro v hv; exact absurd hv (by simp [fallsOf, noFlows]))
        h v hv

/-- The normalizeTy'd slots are atom-fixed (each output atom is its
    own normalization). -/
theorem normalizeTy_atoms_fixed (η : HeapCallableTy) : ∀ (t : Ty),
    ∀ a ∈ normalizeTy η t, normalizeAtom η a = a := by
  intro t a ha
  simp only [normalizeTy, List.mem_map] at ha
  obtain ⟨b, -, hab⟩ := ha
  rw [← hab]
  exact normalizeAtom_idem η b

/-- testTypeP's outputs are atom-fixed (class atoms, boolean and
    string singletons — the normalize never touches them). -/
theorem testTypeP_atoms_fixed (η : HeapCallableTy) (p : Prim) {T : Ty}
    (h : testTypeP p = some T) :
    ∀ a ∈ T, normalizeAtom η a = a := by
  intro a ha
  cases p with
  | pThrowC | pPred _ _ | pIsNormalC | pIsThrowC | pWrapC | pUnwrapC
  | pIsCompletion | pDescField _ | pHasField _ | pHasCall | pHasCtor =>
      have h2 : (none : Option Ty) = some T := by simpa [testTypeP] using h
      exact absurd h2 (by simp)
  | pIsObj =>
      have h2 : [.anyValue (.obj Bool.true), .anyValue (.obj Bool.false)] = T := by
        simpa [testTypeP, objT] using h
      rw [← h2] at ha
      rcases List.mem_cons.mp ha with rfl | ha2
      · rfl
      · rcases List.mem_singleton.mp ha2 with rfl
        rfl
  | pIsNotObj =>
      have h2 : (anyTags.filter (fun c => !c.isObj)).map VTy.anyValue = T := by
        simpa [testTypeP, anyOf] using h
      rw [← h2] at ha
      simp only [List.mem_map] at ha
      obtain ⟨c, -, rfl⟩ := ha
      rfl
  | pIsNotU =>
      have h2 : (anyTags.filter (fun c => c != Ctor.undef)).map VTy.anyValue = T := by
        simpa [testTypeP, anyOf] using h
      rw [← h2] at ha
      simp only [List.mem_map] at ha
      obtain ⟨c, -, rfl⟩ := ha
      rfl
  | pIsU =>
      have h2 : [.anyValue Ctor.undef] = T := by simpa [testTypeP] using h
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      rfl
  | pIsNull =>
      have h2 : [.anyValue Ctor.null] = T := by simpa [testTypeP] using h
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      rfl
  | pNullOrUnd =>
      have h2 : [.anyValue Ctor.undef, .anyValue Ctor.null] = T := by
        simpa [testTypeP] using h
      rw [← h2] at ha
      rcases List.mem_cons.mp ha with rfl | ha2
      · rfl
      · rcases List.mem_singleton.mp ha2 with rfl
        rfl
  | pIsTrue =>
      have h2 : [.isValue (.boolean Bool.true)] = T := by simpa [testTypeP] using h
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      rfl
  | pIsFalse =>
      have h2 : [.isValue (.boolean Bool.false)] = T := by simpa [testTypeP] using h
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      rfl
  | pIsStr st =>
      have h2 : [.isValue (.str st)] = T := by simpa [testTypeP] using h
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      rfl
  | pIsType st =>
      have h2 : typeMask st = T := by simpa [testTypeP] using h
      rw [← h2] at ha
      simp only [typeMask] at ha
      split at ha
      · rcases List.mem_cons.mp ha with rfl | ha3
        · rfl
        · exact absurd ha3 (by simp)
      · rcases List.mem_cons.mp ha with rfl | ha3
        · rfl
        · exact absurd ha3 (by simp)
      · rcases List.mem_cons.mp ha with rfl | ha3
        · rfl
        · exact absurd ha3 (by simp)
      · exact absurd ha (by simp)

/-- A pushed fixed slot extends the world's fixedness. -/
theorem worlds_fixed_push {η : HeapCallableTy} {w : World} {t : Ty}
    (hfix : WorldAtomsFixed η w)
    (ht : ∀ a ∈ t, normalizeAtom η a = a) :
    WorldAtomsFixed η { w with σ := t :: w.σ } :=
  ⟨hfix.1, fun s hs => by
    rcases List.mem_cons.mp hs with h | h
    · rw [h]; exact ht
    · exact hfix.2 s h⟩

/-- A fixed binding and a fixed pushed slot extend the world. -/
theorem worlds_fixed_bind_push {η : HeapCallableTy} {w : World}
    {x : «String»} {t : Ty} {s : Ty}
    (hfix : WorldAtomsFixed η w)
    (ht : ∀ a ∈ t, normalizeAtom η a = a)
    (hs : ∀ a ∈ s, normalizeAtom η a = a) :
    WorldAtomsFixed η { w with Γ := (x, t) :: w.Γ, σ := s :: w.σ } :=
  ⟨fun y t' hlk => by
      have hlk2 : tyLookup ((x, t) :: w.Γ) y = some t' := hlk
      simp only [tyLookup] at hlk2
      split at hlk2
      · injection hlk2 with h3
        rw [← h3]
        exact ht
      · exact hfix.1 y t' hlk2,
    fun s' hs' => by
      rcases List.mem_cons.mp hs' with h | h
      · rw [h]; exact hs
      · exact hfix.2 s' h⟩

/-- A fixed binding alone extends the world (same σ). -/
theorem worlds_fixed_bind {η : HeapCallableTy} {w : World}
    {x : «String»} {t : Ty}
    (hfix : WorldAtomsFixed η w)
    (ht : ∀ a ∈ t, normalizeAtom η a = a) :
    WorldAtomsFixed η { w with Γ := (x, t) :: w.Γ } :=
  ⟨fun y t' hlk => by
      have hlk2 : tyLookup ((x, t) :: w.Γ) y = some t' := hlk
      simp only [tyLookup] at hlk2
      split at hlk2
      · injection hlk2 with h3
        rw [← h3]
        exact ht
      · exact hfix.1 y t' hlk2,
    hfix.2⟩

/-- The meet's output is one of its operands, so fixed operands
    give a fixed meet. -/
theorem meetAtom_fixed {η : HeapCallableTy} (b c : VTy)
    (hb : normalizeAtom η b = b) (hc : normalizeAtom η c = c)
    {m : VTy} (hm : meetAtom b c = some m) :
    normalizeAtom η m = m := by
  cases b with
  | isValue v =>
      cases c with
      | isValue w =>
          simp only [meetAtom] at hm
          split at hm
          · injection hm with hm; rw [← hm]; exact hb
          · exact absurd hm (by simp)
      | anyValue cc =>
          simp only [meetAtom] at hm
          split at hm
          · injection hm with hm; rw [← hm]; exact hb
          · exact absurd hm (by simp)
      | desc _ | complN _ | complT | notPresent =>
          exact absurd hm (by simp [meetAtom])
  | anyValue cc =>
      cases c with
      | isValue v =>
          simp only [meetAtom] at hm
          split at hm
          · injection hm with hm; rw [← hm]; exact hc
          · exact absurd hm (by simp)
      | anyValue cc2 =>
          simp only [meetAtom] at hm
          split at hm
          · injection hm with hm; rw [← hm]; exact hb
          · exact absurd hm (by simp)
      | desc fs2 =>
          cases cc with
          | desc => injection hm with hm; rw [← hm]; exact hc
          | undef | null | bool | num | str | list | obj _ =>
              exact absurd hm (by simp [meetAtom])
      | complN _ | complT | notPresent =>
          exact absurd hm (by simp [meetAtom])
  | desc _ =>
      cases c with
      | desc _ =>
          simp only [meetAtom] at hm
          split at hm
          · injection hm with hm; rw [← hm]; exact hb
          · exact absurd hm (by simp)
      | anyValue cc2 =>
          cases cc2 with
          | desc => injection hm with hm; rw [← hm]; exact hb
          | undef | null | bool | num | str | list | obj _ =>
              exact absurd hm (by simp [meetAtom])
      | isValue _ | complN _ | complT | notPresent =>
          exact absurd hm (by simp [meetAtom])
  | complN _ | complT =>
      exact absurd hm (by simp [meetAtom])
  | notPresent =>
      cases c with
      | notPresent => injection hm with hm; rw [← hm]; rfl
      | _ => exact absurd hm (by simp [meetAtom])

/-- The meet stays in the fixed lattice. -/
theorem meetTy_atoms_fixed {η : HeapCallableTy} {S T : Ty}
    (hS : ∀ a ∈ S, normalizeAtom η a = a)
    (hT : ∀ a ∈ T, normalizeAtom η a = a) :
    ∀ a ∈ meetTy S T, normalizeAtom η a = a := by
  intro a ha
  simp only [meetTy, List.mem_flatMap] at ha
  obtain ⟨b, hb, hbu⟩ := ha
  obtain ⟨c, hc, hcu⟩ := hbu
  cases hme : meetAtom b c with
  | none => rw [hme] at hcu; exact absurd hcu (by simp)
  | some m =>
      rw [hme] at hcu
      rcases List.mem_cons.mp hcu with rfl | h'
      · exact meetAtom_fixed b c (hS b hb) (hT c hc) hme
      · cases h'

/-- removeAtom's outputs are the atom itself (fixed) or the boolean
    puncture atoms (fixed). -/
theorem removeAtom_fixed {η : HeapCallableTy} {a : VTy} {T : Ty}
    (ha : normalizeAtom η a = a) :
    ∀ b ∈ removeAtom a T, normalizeAtom η b = b := by
  intro b hb
  unfold removeAtom at hb
  by_cases h1 : T.any (fun c => tmovesV a c) = true
  · rw [if_pos h1] at hb; exact absurd hb (by simp)
  · rw [if_neg h1] at hb
    by_cases h2 : isBoolClass a = true
    · rw [if_pos h2] at hb
      by_cases h3 : (T.any (isBoolSing Bool.true)
          && T.any (isBoolSing Bool.false)) = true
      · rw [if_pos h3] at hb; exact absurd hb (by simp)
      · rw [if_neg h3] at hb
        by_cases h4 : T.any (isBoolSing Bool.true) = true
        · rw [if_pos h4] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · cases hb'
        · rw [if_neg h4] at hb
          by_cases h5 : T.any (isBoolSing Bool.false) = true
          · rw [if_pos h5] at hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · cases hb'
          · rw [if_neg h5] at hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · cases hb'
    · rw [if_neg h2] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · cases hb'

theorem removeTy_atoms_fixed {η : HeapCallableTy} {S T : Ty}
    (hS : ∀ a ∈ S, normalizeAtom η a = a) :
    ∀ a ∈ removeTy S T, normalizeAtom η a = a := by
  intro a ha
  simp only [removeTy, List.mem_flatMap] at ha
  obtain ⟨b, hb, hbu⟩ := ha
  exact removeAtom_fixed (hS b hb) a hbu

/-- split1's worlds are fixed: the meets/removes keep the Γ-side
    lattice, the pushed verdict atoms are boolean singletons. -/
theorem split1_worlds_fixed (x : «String») (T : Ty) (w : World)
    (hT : ∀ b ∈ T, normalizeAtom w.η b = b)
    (hfix : WorldAtomsFixed w.η w) :
    ∀ u ∈ split1 x T w, WorldAtomsFixed u.η u := by
  intro u hu
  unfold split1 at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      have hSfix : ∀ a ∈ S, normalizeAtom w.η a = a := hfix.1 x S hl
      have hmeets : ∀ a ∈ meetTy S T, normalizeAtom w.η a = a :=
        meetTy_atoms_fixed hSfix hT
      have hrem : ∀ a ∈ removeTy S T, normalizeAtom w.η a = a :=
        removeTy_atoms_fixed hSfix
      have hpushT : ∀ a ∈ [.isValue (.boolean Bool.true)],
          normalizeAtom w.η a = a := fun a ha => by
        rcases List.mem_singleton.mp ha with rfl; rfl
      have hpushF : ∀ a ∈ [.isValue (.boolean Bool.false)],
          normalizeAtom w.η a = a := fun a ha => by
        rcases List.mem_singleton.mp ha with rfl; rfl
      rcases List.mem_append.mp hu with h | h
      · cases hm : meetTy S T with
        | nil => rw [hm] at h; exact absurd h (by simp)
        | cons a as =>
            rw [hm] at h hmeets
            rcases List.mem_cons.mp h with heq | htl
            · subst heq
              exact worlds_fixed_bind_push hfix hmeets hpushT
            · exact absurd htl (by simp)
      · cases hm : removeTy S T with
        | nil => rw [hm] at h; exact absurd h (by simp)
        | cons a as =>
            rw [hm] at h hrem
            rcases List.mem_cons.mp h with heq | htl
            · subst heq
              exact worlds_fixed_bind_push hfix hrem hpushF
            · exact absurd htl (by simp)

/-- splitP1's worlds are fixed (the split bindings are singletons of
    the input binding's atoms). -/
theorem splitP1_worlds_fixed (x : «String») (dec : VTy → Bool) (w : World)
    (hfix : WorldAtomsFixed w.η w) :
    ∀ u ∈ splitP1 x dec w, WorldAtomsFixed u.η u := by
  intro u hu
  unfold splitP1 at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      have hSfix : ∀ a ∈ S, normalizeAtom w.η a = a := hfix.1 x S hl
      have hpush : ∀ (bb : Bool) (v : VTy), v ∈ [.isValue (.boolean bb)] →
          normalizeAtom w.η v = v := fun _ v ha => by
        rcases List.mem_singleton.mp ha with rfl; rfl
      rcases List.mem_flatMap.mp hu with ⟨a, ha, hmem⟩
      simp only [splitP1At] at hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · subst heq
        exact worlds_fixed_bind_push hfix
          (fun a' ha' => by
            rcases List.mem_singleton.mp ha' with rfl
            exact hSfix _ ha) (hpush (dec a))
      · exact absurd htl (by simp)

/-- splitP1Und's worlds are fixed (the any-desc und split pushes
    boolean singletons; the rest routes to splitP1At). -/
theorem splitP1Und_worlds_fixed (x : «String») (b : Bool) (dec : VTy → Bool)
    (w : World) (hfix : WorldAtomsFixed w.η w) :
    ∀ u ∈ splitP1Und x b dec w, WorldAtomsFixed u.η u := by
  intro u hu
  unfold splitP1Und at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      have hSfix : ∀ a ∈ S, normalizeAtom w.η a = a := hfix.1 x S hl
      have hpush : ∀ (bb : Bool) (v : VTy), v ∈ [.isValue (.boolean bb)] →
          normalizeAtom w.η v = v := fun _ v ha => by
        rcases List.mem_singleton.mp ha with rfl; rfl
      rcases List.mem_flatMap.mp hu with ⟨a, ha, hmem⟩
      have hbind : ∀ (bb : Bool),
          WorldAtomsFixed w.η
              { w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean bb)] :: w.σ } :=
        fun bb => worlds_fixed_bind_push hfix
          (fun a' ha' => by
            rcases List.mem_singleton.mp ha' with rfl
            exact hSfix _ ha) (hpush bb)
      cases a with
      | anyValue c =>
          cases c with
          | desc =>
              rcases List.mem_cons.mp hmem with heq | htl
              · subst heq
                exact hbind b
              · rcases List.mem_singleton.mp htl with rfl
                exact hbind (!b)
          | undef | null | bool | num | str | list | obj _ =>
              simp only [splitP1At] at hmem
              rcases List.mem_cons.mp hmem with heq | htl
              · subst heq
                exact hbind (dec _ == b)
              · exact absurd htl (by simp)
      | isValue v | desc _ | complN _ | complT | notPresent =>
          simp only [splitP1At] at hmem
          rcases List.mem_cons.mp hmem with heq | htl
          · subst heq
            exact hbind (dec _ == b)
          · exact absurd htl (by simp)

/-- markDebt preserves the worlds' fixedness (it only records the
    debt on assumes). -/
theorem markDebt_worlds_fixed {η : HeapCallableTy} (why : «String»)
    (res : TCResult)
    (h : ∀ v ∈ fallsOf res, WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (markDebt why res), WorldAtomsFixed η v := by
  unfold markDebt
  cases res with
  | reject s w => intro v hv; exact absurd hv (by simp [fallsOf])
  | flows f => exact h

/-- boolBranchTC preserves the worlds' fixedness. -/
theorem boolBranchTC_worlds_fixed {η : HeapCallableTy} (site : Instr)
    (ts : Ty) (tRes fRes : TCResult)
    (ht : ∀ v ∈ fallsOf tRes, WorldAtomsFixed η v)
    (hf : ∀ v ∈ fallsOf fRes, WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (boolBranchTC site ts tRes fRes), WorldAtomsFixed η v := by
  unfold boolBranchTC
  refine foldl_mergeTC_worlds_fixed ts
    (fun a =>
      match a with
      | .isValue (.boolean Bool.true) => tRes
      | .isValue (.boolean Bool.false) => fRes
      | .anyValue .bool => mergeTC tRes fRes
      | _ => .reject site "loop verdict is not boolean") vacOk ?_ ?_
  · intro v hv; exact absurd hv (by simp [fallsOf, vacOk])
  · intro a ha
    cases a with
    | isValue bv =>
        cases bv with
        | boolean b =>
            cases b with
            | true => exact ht
            | false => exact hf
        | undefined | null | listV _ | number _ | str _ | obj _
        | descV _ | compl _ _ => intro v hv; exact absurd hv (by simp [fallsOf])
    | anyValue c =>
        cases c with
        | bool => intro v hv; exact mergeTC_worlds_fixed _ _ ht hf v hv
        | _ => intro v hv; exact absurd hv (by simp [fallsOf])
    | complN _ | complT | desc _ | notPresent =>
        intro v hv; exact absurd hv (by simp [fallsOf])

/-- checkRepeatWhileCore preserves the falls' worlds-fixedness. -/
theorem checkRepeatWhileCore_worlds_fixed {η : HeapCallableTy}
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (entryTy : Option Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (htail : ∀ v ∈ fallsOf (tailInvariant ()), WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldAtomsFixed η v := by
  intro u hu
  unfold checkRepeatWhileCore at hu
  cases hσ : w.σ with
  | cons t σ' => rw [hσ] at hu; exact absurd hu (by simp [fallsOf])
  | nil =>
    rw [hσ] at hu
    dsimp only at hu
    cases het : entryTy with
    | none => rw [het] at hu; exact absurd hu (by simp [fallsOf])
    | some t =>
      rw [het] at hu
      dsimp only at hu
      by_cases htm : tmoves t [VTy.anyValue Ctor.bool] = true
      · rw [if_pos htm] at hu
        cases hbe : bodyEntry with
        | reject s why => rw [hbe] at hu; exact absurd hu (by simp [fallsOf])
        | flows fb =>
          rw [hbe] at hu
          dsimp only at hu
          by_cases hneu : worldsStacksEmpty fb.falls = true
          · rw [if_pos hneu] at hu
            cases hty : typeOfE sigs
                (genericJoinEnv w.η w.Γ fb.falls (instrsWrites body)) c with
            | none => rw [hty] at hu; exact absurd hu (by simp [fallsOf])
            | some tj =>
              rw [hty] at hu
              dsimp only at hu
              by_cases htm2 : tmoves tj [VTy.anyValue Ctor.bool] = true
              · rw [if_pos htm2] at hu
                cases hbi : bodyInvariant with
                | reject s why => rw [hbi] at hu; exact absurd hu (by simp [fallsOf])
                | flows fj =>
                  rw [hbi] at hu
                  dsimp only at hu
                  split at hu
                  · -- the stability guard TRUE
                    split at hu
                    · -- boolOnlyTrue tj TRUE: falls = []
                      exact absurd hu (by simp [fallsOf])
                    · -- boolOnlyTrue tj FALSE: falseResult = tailInvariant ()
                      rename_i _hstab _rbody fb heq
                      by_cases hbot : boolOnlyTrue tj = true
                      · rw [if_pos hbot] at heq hu
                        exact absurd hu (by simp [fallsOf])
                      · rw [if_neg hbot] at heq hu
                        have hmem : u ∈ fallsOf (tailInvariant ()) := by
                          rw [heq]
                          exact hu
                        exact htail u hmem
                  · -- the stability guard FALSE
                    exact absurd hu (by simp [fallsOf])
              · rw [if_neg htm2] at hu
                exact absurd hu (by simp [fallsOf])
          · rw [if_neg hneu] at hu
            exact absurd hu (by simp [fallsOf])
      · rw [if_neg htm] at hu
        exact absurd hu (by simp [fallsOf])

/-- checkRepeatWhileAux preserves the falls' worlds-fixedness. -/
theorem checkRepeatWhileAux_worlds_fixed {η : HeapCallableTy}
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr)
    (entryTy : Option Ty) (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (hcoreS : ∀ t : Ty, ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest
      (some (normalizeTy w.η t)) bodyEntry bodyInvariant tailEntry tailInvariant),
      WorldAtomsFixed η v)
    (htail : ∀ v ∈ fallsOf (tailEntry ()), WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (checkRepeatWhileAux sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldAtomsFixed η v := by
  intro u hu
  unfold checkRepeatWhileAux at hu
  split at hu
  · split at hu
    · exact absurd hu (by simp [fallsOf])
    · dsimp only at hu
      split at hu
      · -- tmoves tn [anyValue .bool] TRUE: the boolBranch fork
        exact boolBranchTC_worlds_fixed (.kRepeatTest c body)
          _ _ (tailEntry ()) (fun u hu => hcoreS _ u hu) htail u hu
      · exact absurd hu (by simp [fallsOf])
  · exact absurd hu (by simp [fallsOf])

/-- checkRepeatTestAux preserves the falls' worlds-fixedness. -/
theorem checkRepeatTestAux_worlds_fixed {η : HeapCallableTy}
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (ts : Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (hcoreN : ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest none
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldAtomsFixed η v)
    (hcoreS : ∀ t : Ty, ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest
      (some (normalizeTy w.η t)) bodyEntry bodyInvariant tailEntry tailInvariant),
      WorldAtomsFixed η v)
    (htail : ∀ v ∈ fallsOf (tailEntry ()), WorldAtomsFixed η v) :
    ∀ v ∈ fallsOf (checkRepeatTestAux sigs r w c body rest ts
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldAtomsFixed η v := by
  intro u hu
  refine boolBranchTC_worlds_fixed (η := η) (.kRepeatTest c body) ts
    (match typeOfE sigs w.Γ c with
     | none =>
         checkRepeatWhileCore sigs r w c body rest none
           bodyEntry bodyInvariant tailEntry tailInvariant
     | some t =>
         checkRepeatWhileCore sigs r w c body rest
           (some (normalizeTy w.η t)) bodyEntry bodyInvariant
           tailEntry tailInvariant)
    (tailEntry ()) ?_ htail u hu
  cases hty : typeOfE sigs w.Γ c with
  | none => exact hcoreN
  | some t => exact hcoreS t

theorem markThrow_falls_eta {X : HeapCallableTy} (sigs : SigTable) (ex : Expr)
    (res : TCResult) (h : ∀ v ∈ fallsOf res, v.η = X) :
    ∀ v ∈ fallsOf (markThrow sigs ex res), v.η = X := by
  unfold markThrow
  cases res with
  | reject s why => intro v hv; exact absurd hv (by simp [fallsOf])
  | flows fr => exact h

/-- markDebt preserves the falls' eta (it only touches assumes). -/
theorem markDebt_falls_eta {X : HeapCallableTy} (why : «String») (res : TCResult)
    (h : ∀ v ∈ fallsOf res, v.η = X) :
    ∀ v ∈ fallsOf (markDebt why res), v.η = X := by
  unfold markDebt
  cases res with
  | reject s w => intro v hv; exact absurd hv (by simp [fallsOf])
  | flows f => exact h

/-- boolBranchTC preserves the falls' eta. -/
theorem boolBranchTC_falls_eta {X : HeapCallableTy} (site : Instr) (ts : Ty)
    (tRes fRes : TCResult)
    (ht : ∀ v ∈ fallsOf tRes, v.η = X) (hf : ∀ v ∈ fallsOf fRes, v.η = X) :
    ∀ v ∈ fallsOf (boolBranchTC site ts tRes fRes), v.η = X := by
  unfold boolBranchTC
  refine foldl_mergeTC_falls_eta ts
    (fun a =>
      match a with
      | .isValue (.boolean Bool.true) => tRes
      | .isValue (.boolean Bool.false) => fRes
      | .anyValue .bool => mergeTC tRes fRes
      | _ => .reject site "loop verdict is not boolean") vacOk ?_ ?_
  · intro v hv; exact absurd hv (by simp [fallsOf, vacOk])
  · intro a ha
    cases a with
    | isValue bv =>
        cases bv with
        | boolean b =>
            cases b with
            | true => exact ht
            | false => exact hf
        | undefined | null | listV _ | number _ | str _ | obj _
        | descV _ | compl _ _ =>
            intro v hv; exact absurd hv (by simp [fallsOf])
    | anyValue c =>
        cases c with
        | bool => intro v hv; exact mergeTC_falls_eta tRes fRes ht hf v hv
        | _ => intro v hv; exact absurd hv (by simp [fallsOf])
    | complN _ | complT | desc _ | notPresent =>
        intro v hv; exact absurd hv (by simp [fallsOf])

/-- checkRepeatWhileCore preserves the falls' eta: the only falls it
    produces are the tail invariant's (or none). -/
theorem checkRepeatWhileCore_falls_eta {X : HeapCallableTy}
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (entryTy : Option Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (htail : ∀ v ∈ fallsOf (tailInvariant ()), v.η = X) :
    ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant), v.η = X := by
  intro v hv
  unfold checkRepeatWhileCore at hv
  cases hσ : w.σ with
  | cons t σ' => rw [hσ] at hv; exact absurd hv (by simp [fallsOf])
  | nil =>
    rw [hσ] at hv
    dsimp only at hv
    cases het : entryTy with
    | none => rw [het] at hv; exact absurd hv (by simp [fallsOf])
    | some t =>
      rw [het] at hv
      dsimp only at hv
      by_cases htm : tmoves t [VTy.anyValue Ctor.bool] = true
      · rw [if_pos htm] at hv
        cases hbe : bodyEntry with
        | reject s why => rw [hbe] at hv; exact absurd hv (by simp [fallsOf])
        | flows fb =>
          rw [hbe] at hv
          dsimp only at hv
          by_cases hneu : worldsStacksEmpty fb.falls = true
          · rw [if_pos hneu] at hv
            cases hty : typeOfE sigs
                (genericJoinEnv w.η w.Γ fb.falls (instrsWrites body)) c with
            | none => rw [hty] at hv; exact absurd hv (by simp [fallsOf])
            | some tj =>
              rw [hty] at hv
              dsimp only at hv
              by_cases htm2 : tmoves tj [VTy.anyValue Ctor.bool] = true
              · rw [if_pos htm2] at hv
                cases hbi : bodyInvariant with
                | reject s why => rw [hbi] at hv; exact absurd hv (by simp [fallsOf])
                | flows fj =>
                  rw [hbi] at hv
                  dsimp only at hv
                  split at hv
                  · -- the stability guard TRUE
                    split at hv
                    · -- boolOnlyTrue tj TRUE: falls = []
                      exact absurd hv (by simp [fallsOf])
                    · -- boolOnlyTrue tj FALSE: falseResult = tailInvariant ()
                      rename_i _hstab _rbody fb heq
                      by_cases hbot : boolOnlyTrue tj = true
                      · rw [if_pos hbot] at heq hv
                        exact absurd hv (by simp [fallsOf])
                      · rw [if_neg hbot] at heq hv
                        have hmem : v ∈ fallsOf (tailInvariant ()) := by
                          rw [heq]
                          exact hv
                        exact htail v hmem
                  · -- the stability guard FALSE
                    exact absurd hv (by simp [fallsOf])
              · rw [if_neg htm2] at hv
                exact absurd hv (by simp [fallsOf])
          · rw [if_neg hneu] at hv
            exact absurd hv (by simp [fallsOf])
      · rw [if_neg htm] at hv
        exact absurd hv (by simp [fallsOf])

/-- checkRepeatWhileAux preserves the falls' eta. -/
theorem checkRepeatWhileAux_falls_eta {X : HeapCallableTy}
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr)
    (entryTy : Option Ty) (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (hcoreS : ∀ t : Ty, ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest
      (some (normalizeTy w.η t)) bodyEntry bodyInvariant tailEntry tailInvariant), v.η = X)
    (htail : ∀ v ∈ fallsOf (tailEntry ()), v.η = X) :
    ∀ v ∈ fallsOf (checkRepeatWhileAux sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant), v.η = X := by
  intro v hv
  unfold checkRepeatWhileAux at hv
  split at hv
  · split at hv
    · exact absurd hv (by simp [fallsOf])
    · dsimp only at hv
      split at hv
      · -- tmoves tn: TRUE arm — the boolBranchTC
        refine boolBranchTC_falls_eta _ _ _ _ ?_ htail v hv
        exact hcoreS _
      · exact absurd hv (by simp [fallsOf])
  · exact absurd hv (by simp [fallsOf])

/-- checkRepeatTestAux preserves the falls' eta. -/
theorem checkRepeatTestAux_falls_eta {X : HeapCallableTy}
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (ts : Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (hcoreN : ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest none
      bodyEntry bodyInvariant tailEntry tailInvariant), v.η = X)
    (hcoreS : ∀ t : Ty, ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest
      (some (normalizeTy w.η t)) bodyEntry bodyInvariant tailEntry tailInvariant), v.η = X)
    (htail : ∀ v ∈ fallsOf (tailEntry ()), v.η = X) :
    ∀ v ∈ fallsOf (checkRepeatTestAux sigs r w c body rest ts
      bodyEntry bodyInvariant tailEntry tailInvariant), v.η = X := by
  intro v hv
  refine boolBranchTC_falls_eta (.kRepeatTest c body) ts
    (match typeOfE sigs w.Γ c with
     | none =>
         checkRepeatWhileCore sigs r w c body rest none
           bodyEntry bodyInvariant tailEntry tailInvariant
     | some t =>
         checkRepeatWhileCore sigs r w c body rest
           (some (normalizeTy w.η t)) bodyEntry bodyInvariant
           tailEntry tailInvariant)
    (tailEntry ()) ?_ htail v hv
  cases hty : typeOfE sigs w.Γ c with
  | none => exact hcoreN
  | some t => exact hcoreS t

set_option maxHeartbeats 4000000 in
/-- THE falls' eta preservation: every world checkSeq falls to
    shares the input world's eta. This discharges LoopFuel's
    BodyEtaPreserved and the eta-cast the join covariance needs. -/
theorem checkSeq_falls_eta (sigs : SigTable) (r : Ty) (w : World)
    (seq : List Instr) :
    ∀ v ∈ fallsOf (checkSeq sigs r w seq), v.η = w.η := by
  induction sigs, r, w, seq using checkSeq.induct
  case motive2 => rename_i sigs r w writes body rest site; exact (∀ v ∈ fallsOf (checkLoopFixed sigs r w writes body rest site), v.η = w.η : Prop)
  case motive3 => rename_i η sigs r body writes σ Γ; exact (True : Prop)
  case motive4 => rename_i sigs r w x body rest elems; exact (∀ v ∈ fallsOf (checkForList sigs r w x body rest elems), v.η = w.η : Prop)
  case case1 =>
    rename_i sigs r w
    intro v hv
    simp only [checkSeq, fallsOf] at hv
    rcases List.mem_singleton.mp hv with rfl
    rfl
  case case2 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro v hv
    simp only [checkSeq, hσ, htm, fallsOf] at hv
    exact absurd hv (by simp)
  case case3 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro v hv
    simp only [checkSeq, hσ, htm, fallsOf] at hv
    exact absurd hv (by simp)
  case case4 =>
    rename_i sigs r w tail hσ
    intro v hv
    simp only [checkSeq, hσ, fallsOf] at hv
    exact absurd hv (by simp)
  case case5 =>
    rename_i sigs r w t e rest hσ
    intro v hv
    simp only [checkSeq, hσ, fallsOf] at hv
    exact absurd hv (by simp)
  case case6 =>
    rename_i sigs r w t e rest ts σ' hσ ih2 ih1
    intro v hv
    simp only [checkSeq, hσ, fallsOf] at hv
    refine foldl_mergeTC_falls_eta ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w with σ := σ' } (t ++ rest)
        | .isValue (.boolean Bool.false) =>
            checkSeq sigs r { w with σ := σ' } (e ++ rest)
        | .anyValue .bool =>
            mergeTC (checkSeq sigs r { w with σ := σ' } (t ++ rest))
              (checkSeq sigs r { w with σ := σ' } (e ++ rest))
        | _ => .reject (.kIte t e) "kIte: verdict is not boolean") vacOk ?_ ?_ v hv
    · intro v hv; exact absurd hv (by simp [fallsOf, vacOk])
    · intro a ha
      cases a with
      | isValue bv =>
          cases bv with
          | boolean b =>
              cases b with
              | true => exact ih2
              | false => exact ih1
          | undefined | null | listV _ | number _ | str _ | obj _
          | descV _ | compl _ _ =>
              intro v hv; exact absurd hv (by simp [fallsOf])
      | anyValue c =>
          cases c with
          | bool =>
              intro v hv
              exact mergeTC_falls_eta _ _ ih2 ih1 v hv
          | _ => intro v hv; exact absurd hv (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent =>
          intro v hv; exact absurd hv (by simp [fallsOf])
  case case7 =>
    rename_i sigs r w x rest hnone ih
    intro v hv
    simp only [checkSeq, hnone, fallsOf] at hv
    exact ih v hv
  case case8 =>
    rename_i sigs r w x rest S hsome ih
    intro v hv
    simp only [checkSeq, fallsOf, hsome] at hv
    exact forkTC_falls_eta (X := w.η) (Instr.kEval (Expr.varNotPresent x))
      (split1 x [VTy.notPresent] w) (fun u => checkSeq sigs r u rest)
      (split1_worlds_eta x [VTy.notPresent] w)
      (fun u hu v hv => (ih u v hv).trans (split1_worlds_eta x [VTy.notPresent] w u hu)) v hv
  case case9 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case10 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case11 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case12 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case13 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case14 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case15 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case16 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case17 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case18 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case19 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case20 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case21 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case22 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case23 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case24 =>
    rename_i ih
    intro v hv
    rw [checkSeq] at hv
    exact ih v hv
  case case25 =>
    rename_i hguard ih
    intro v hv
    rw [checkSeq, if_pos hguard] at hv
    exact ih v hv
  case case26 =>
    rename_i hnot hnone
    intro v hv
    rw [checkSeq, if_neg hnot, hnone] at hv
    exact absurd hv (by simp [fallsOf])
  case case27 =>
    rename_i sigs r w b f x rest hnot S hsome ih
    intro v hv
    rw [checkSeq, if_neg hnot, hsome] at hv
    exact markThrow_falls_eta sigs
      (Expr.isBoolVal b (Expr.call f [Expr.nv x])) _ ih v hv
  case case28 =>
    rename_i sigs r w c body rest ih4 ih3 ih2 ih1
    have htail : ∀ (v : World), v ∈ fallsOf (checkSeq sigs r
        { η := w.η, Γ := genericJoinEnv w.η w.Γ (match checkSeq sigs r w body with
          | TCResult.flows fb => fb.falls | TCResult.reject _ _ => []) (instrsWrites body),
          σ := w.σ } rest) → v.η = w.η := ih1
    intro v hv
    rw [checkSeq] at hv
    refine markThrow_falls_eta sigs c _ ?_ v hv
    exact checkRepeatWhileAux_falls_eta (X := w.η) sigs r w c body rest _ _ _ _ _
      (fun t => checkRepeatWhileCore_falls_eta (X := w.η) sigs r w c body rest _ _ _ _ _ htail) ih2
  case case29 =>
    rename_i hnone
    intro v hv
    rw [checkSeq, hnone] at hv
    · exact absurd hv (by simp [fallsOf])
    all_goals assumption
  case case30 =>
    rename_i sigs r w rest hsome ih
    intro v hv
    rw [checkSeq, hsome] at hv
    · exact markThrow_falls_eta _ _ _ ih v hv
    all_goals assumption
  case case31 =>
    rename_i sigs r w x rest f b dec hsome ih
    intro v hv
    rw [checkSeq, hsome] at hv
    · exact forkTC_falls_eta (X := w.η) (Instr.kTestVar x (Prim.pPred f b))
        (splitP1Und x b dec w) (fun u => checkSeq sigs r u rest)
        (splitP1Und_worlds_eta x b dec w)
        (fun u hu v hv => (ih u v hv).trans (splitP1Und_worlds_eta x b dec w u hu)) v hv
    all_goals assumption
  case case32 =>
    rename_i sigs r w x rest f hdec hnone
    intro v hv
    rw [checkSeq, hdec, hnone] at hv
    exact absurd hv (by simp [fallsOf])
  case case33 =>
    rename_i x rest f b hdec S hsome ih
    intro v hv
    rw [checkSeq, hdec, hsome] at hv
    exact ih v hv
  case case34 =>
    rename_i sigs r w x rest dec hsome ih
    intro v hv
    rw [checkSeq, hsome] at hv
    exact forkTC_falls_eta (Instr.kTestVar x (Prim.pIsNormalC))
      _ _ (splitP1_worlds_eta x dec _)
      (fun u hu v hv => (ih u v hv).trans (splitP1_worlds_eta x dec _ u hu)) v hv
  case case35 =>
    rename_i x rest hdec hnone
    intro v hv
    rw [checkSeq, hdec, hnone] at hv
    exact absurd hv (by simp [fallsOf])
  case case36 =>
    rename_i sigs r w x rest hdec hsome ih
    intro v hv
    rw [checkSeq, hdec, hsome] at hv
    exact ih v hv
  case case37 =>
    rename_i sigs r w x rest dec hsome ih
    intro v hv
    rw [checkSeq, hsome] at hv
    exact forkTC_falls_eta (Instr.kTestVar x (Prim.pIsThrowC))
      _ _ (splitP1_worlds_eta x dec _)
      (fun u hu v hv => (ih u v hv).trans (splitP1_worlds_eta x dec _ u hu)) v hv
  case case38 =>
    rename_i x rest hdec hnone
    intro v hv
    rw [checkSeq, hdec, hnone] at hv
    exact absurd hv (by simp [fallsOf])
  case case39 =>
    rename_i sigs r w x rest S hlook hdec ih
    intro v hv
    rw [checkSeq, hdec, hlook] at hv
    exact ih v hv
  case case40 =>
    rename_i sigs r w x p rest ps htest hpred hnormal hthrow ih
    intro v hv
    rw [checkSeq, htest] at hv
    · exact forkTC_falls_eta (X := w.η) (Instr.kTestVar x p)
        (split1 x ps w) (fun u => checkSeq sigs r u rest)
        (split1_worlds_eta x ps w)
        (fun u hu v hv => (ih u v hv).trans (split1_worlds_eta x ps w u hu)) v hv
    all_goals assumption
  case case41 =>
    rename_i sigs r w x p rest htest hlook hpred hnormal hthrow
    intro v hv
    rw [checkSeq, htest, hlook] at hv
    · exact absurd hv (by simp [fallsOf])
    all_goals assumption
  case case42 =>
    rename_i sigs r w x p rest htest S hlook hpred hnormal hthrow ih
    intro v hv
    rw [checkSeq, htest, hlook] at hv
    · exact ih v hv
    all_goals assumption
  case case43 =>
    rename_i sigs r w c body rest hpop
    intro v hv
    simp only [checkSeq, hpop, fallsOf] at hv
    exact absurd hv (by simp)
  case case44 =>
    rename_i sigs r w c body rest hpop hnil
    intro v hv
    rw [checkSeq, hpop, hnil] at hv
    exact absurd hv (by simp [fallsOf])
  case case45 =>
    rename_i sigs r w c body rest hpop ts σ' hσ _ _ _ _ ihr0 ihrjoin
    intro v hv
    rw [checkSeq, hpop, hσ] at hv
    dsimp only at hv
    refine checkRepeatTestAux_falls_eta (X := w.η) sigs r
      { w with σ := σ' } c body rest ts
      (checkSeq sigs r { w with σ := σ' } body)
      (checkSeq sigs r
        ({ { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } : World)
        body)
      (fun _ => checkSeq sigs r { w with σ := σ' } rest)
      (fun _ => checkSeq sigs r
        ({ { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } : World)
        rest) ?_ ?_ ?_ v hv
    · intro v hv2
      exact checkRepeatWhileCore_falls_eta (X := w.η) sigs r
        { w with σ := σ' } c body rest none _ _ _ _ ihrjoin v hv2
    · intro t v hv2
      exact checkRepeatWhileCore_falls_eta (X := w.η) sigs r
        { w with σ := σ' } c body rest (some (normalizeTy w.η t)) _ _ _ _ ihrjoin v hv2
    · intro v hv2
      exact ihr0 v hv2
  case case46 =>
    rename_i sigs r w c body rest hpop
    intro v hv
    simp only [checkSeq, hpop, fallsOf] at hv
    exact absurd hv (by simp)
  case case47 =>
    rename_i sigs r w x body rest hpop
    intro v hv
    simp only [checkSeq, hpop, fallsOf] at hv
    exact absurd hv (by simp)
  case case48 =>
    rename_i sigs r w x body rest hpop ts σ' hσ w₀ ih3 ih2 ih1
    intro v hv
    rw [checkSeq, hpop] at hv
    dsimp only at hv
    rw [hσ] at hv
    dsimp only at hv
    refine foldl_mergeTC_falls_eta (X := w.η) ts _ vacOk ?_ ?_ v hv
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, vacOk])
    · intro a ha v2 hv2
      cases a with
      | isValue vv =>
          cases vv with
          | listV vs => exact ih3 vs v2 hv2
          | undefined => exact absurd hv2 (by simp [fallsOf])
          | null => exact absurd hv2 (by simp [fallsOf])
          | boolean _ => exact absurd hv2 (by simp [fallsOf])
          | number _ => exact absurd hv2 (by simp [fallsOf])
          | str _ => exact absurd hv2 (by simp [fallsOf])
          | obj _ => exact absurd hv2 (by simp [fallsOf])
          | descV _ => exact absurd hv2 (by simp [fallsOf])
          | compl _ _ => exact absurd hv2 (by simp [fallsOf])
      | anyValue cc =>
          cases cc with
          | list => exact mergeTC_falls_eta _ _ ih2 ih1 v2 hv2
          | undef => exact absurd hv2 (by simp [fallsOf])
          | null => exact absurd hv2 (by simp [fallsOf])
          | bool => exact absurd hv2 (by simp [fallsOf])
          | num => exact absurd hv2 (by simp [fallsOf])
          | str => exact absurd hv2 (by simp [fallsOf])
          | obj _ => exact absurd hv2 (by simp [fallsOf])
          | desc => exact absurd hv2 (by simp [fallsOf])
      | complN _ => exact absurd hv2 (by simp [fallsOf])
      | complT => exact absurd hv2 (by simp [fallsOf])
      | desc _ => exact absurd hv2 (by simp [fallsOf])
      | notPresent => exact absurd hv2 (by simp [fallsOf])
  case case49 =>
    rename_i hpop hnil
    intro v hv
    rw [checkSeq, hpop, hnil] at hv
    exact absurd hv (by simp [fallsOf])
  case case50 =>
    rename_i sigs r w x body rest hpop
    intro v hv
    simp only [checkSeq, hpop, fallsOf] at hv
    exact absurd hv (by simp)
  case case51 =>
    rename_i sigs r w x elems body rest ih
    intro v hv
    simp only [checkSeq, fallsOf] at hv
    exact ih v hv
  case case52 =>
    rename_i sigs r w rest hσ
    intro v hv
    simp only [checkSeq, hσ, fallsOf] at hv
    exact absurd hv (by simp)
  case case53 =>
    rename_i sigs r w rest ts σ' hσ ih1
    intro v hv
    rw [checkSeq, hσ] at hv
    dsimp only at hv
    refine foldl_mergeTC_falls_eta (X := w.η) ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) => checkSeq sigs r { w with σ := σ' } rest
        | .isValue (.boolean Bool.false) | .anyValue .bool =>
            markDebt "assert obligation not discharged"
              (checkSeq sigs r { w with σ := σ' } rest)
        | _ => .reject .kAssert "assert: verdict is not boolean") vacOk ?_ ?_ v hv
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, vacOk])
    · intro a ha v2 hv2
      cases a with
      | isValue vv =>
          cases vv with
          | boolean b =>
              cases b with
              | true => exact ih1 v2 hv2
              | false => exact markDebt_falls_eta _ _ ih1 v2 hv2
          | undefined => exact absurd hv2 (by simp [fallsOf])
          | null => exact absurd hv2 (by simp [fallsOf])
          | number _ => exact absurd hv2 (by simp [fallsOf])
          | str _ => exact absurd hv2 (by simp [fallsOf])
          | obj _ => exact absurd hv2 (by simp [fallsOf])
          | descV _ => exact absurd hv2 (by simp [fallsOf])
          | compl _ _ => exact absurd hv2 (by simp [fallsOf])
          | listV _ => exact absurd hv2 (by simp [fallsOf])
      | anyValue cc =>
          cases cc with
          | bool => exact markDebt_falls_eta _ _ ih1 v2 hv2
          | undef => exact absurd hv2 (by simp [fallsOf])
          | null => exact absurd hv2 (by simp [fallsOf])
          | num => exact absurd hv2 (by simp [fallsOf])
          | str => exact absurd hv2 (by simp [fallsOf])
          | obj _ => exact absurd hv2 (by simp [fallsOf])
          | desc => exact absurd hv2 (by simp [fallsOf])
          | list => exact absurd hv2 (by simp [fallsOf])
      | complN _ => exact absurd hv2 (by simp [fallsOf])
      | complT => exact absurd hv2 (by simp [fallsOf])
      | desc _ => exact absurd hv2 (by simp [fallsOf])
      | notPresent => exact absurd hv2 (by simp [fallsOf])
  case case54 =>
    rename_i sigs r w i rest hstep
    intro v hv
    simp only [checkSeq, hstep, fallsOf] at hv
    exact absurd hv (by simp)
  case case55 =>
    rename_i sigs r w i rest d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 ws hstep ih1
    intro v hv
    rw [checkSeq, hstep] at hv
    · refine forkTC_falls_eta (X := w.η) i ws (fun u => checkSeq sigs r u rest) ?_ ?_ v hv
      · intro u hu
        have h := step1_worlds_eta sigs i w u
        rw [hstep] at h
        exact h hu
      · intro u hu v2 hv2
        have hueta : u.η = w.η := by
          have h := step1_worlds_eta sigs i w u
          rw [hstep] at h
          exact h hu
        exact (ih1 u v2 hv2).trans hueta
    all_goals assumption
  case case56 =>
    rename_i sigs r w writes body rest site Γstar site' why hbody ih2 ih1
    intro v hv
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.reject site' why := hbody
    simp only [checkLoopFixed, hb, fallsOf] at hv
    exact absurd hv (by simp)
  case case57 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks fr hrest
      ih3 ih2 ih1
    intro v hv
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    have hr : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs r
            body writes w.σ) (bigBound body) w.Γ) fb.falls writes,
          σ := w.σ } rest
        = TCResult.flows fr := hrest
    simp only [checkLoopFixed, hb, hstacks, hr, fallsOf] at hv
    exact ih1 v (by rw [hr]; exact hv)
  case case58 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks hrest
      ih3 ih2 ih1
    intro v hv
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, hstacks] at hv
    cases hres : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η Γstar fb.falls writes, σ := w.σ } rest with
    | flows fr => exact absurd hres (hrest fr)
    | reject s why =>
        rw [hres] at hv
        exact absurd hv (by simp [fallsOf])
  case case59 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks ih2 ih1
    intro v hv
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, if_neg hstacks, fallsOf] at hv
    exact absurd hv (by simp)
  case case60 =>
    rename_i η sigs r body writes σ Γ a hbody ih1
    exact True.intro
  case case61 =>
    rename_i η sigs r body writes σ Γ s why hbody ih1
    exact True.intro
  case case62 =>
    rename_i sigs r w x body rest ih
    intro v hv
    simp only [checkForList, fallsOf] at hv
    exact ih v hv
  case case63 =>
    rename_i sigs r w x body rest v0 vs' site why hblock ih
    intro v hv
    simp only [checkForList, hblock, fallsOf] at hv
    exact absurd hv (by simp)
  case case64 =>
    rename_i sigs r w x body rest v0 vs' fb hblock ih2 ih1
    intro v hv
    simp only [checkForList, hblock] at hv
    refine foldl_mergeTC_falls_eta (X := w.η) fb.falls
      (fun u => checkForList sigs r u x body rest vs') noFlows ?_ ?_ v hv
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, noFlows])
    · intro u hu v2 hv2
      have hueta : u.η = w.η := ih2 u (by rw [hblock]; exact hu)
      exact (ih1 u v2 hv2).trans hueta

/-- tyLookup distributes over append (the SR-side form; LoopFuel's
    proofs see it through the import). -/
theorem tyLookup_append (Γ1 Γ2 : TyEnv) (x : «String») :
    tyLookup (Γ1 ++ Γ2) x =
      (tyLookup Γ1 x).orElse (fun _ => tyLookup Γ2 x) := by
  induction Γ1 with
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

/-! # The join-monotonicity stack (relocated from LoopFuel).
The join covariance lemmas are SR-level material (they relate
the worldLe/envLe/envCov of the joined worlds); the
checkSeq_specialize loop cases consume them directly. LoopFuel
imports these from here. -/
/-- A successful lookup witnesses a pair in the list. -/
theorem tyLookup_ne_none_of_mem : ∀ (Γ : TyEnv) (x : «String») (t : Ty),
    (x, t) ∈ Γ → tyLookup Γ x ≠ none := by
  intro Γ
  induction Γ with
  | nil => intro x t h; exact absurd h (by simp)
  | cons hd Γ ih =>
      obtain ⟨n, t₀⟩ := hd
      intro x t h
      show (if n == x then some t₀ else tyLookup Γ x) ≠ none
      cases hnx : n == x with
      | true => simp
      | false =>
          refine ih x t ?_
          rcases List.mem_cons.mp h with he | htl
          · exact absurd he (by
              intro hxy
              injection hxy with h1
              rw [← h1] at hnx
              simp at hnx)
          · exact htl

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

/-- (local copy — LoopFuel has the same) the generalization's image is
    normalize-fixed: genAtom never outputs an isValue, so the
    normalize's only lifting arm is unreachable on its outputs. -/
theorem genAtom_fixed_local (η : HeapCallableTy) : ∀ a : VTy,
    normalizeAtom η (generalizeAtom η a) = generalizeAtom η a := by
  intro a
  induction a with
  | isValue v =>
      cases v with
      | obj loc => simp [generalizeAtom, normalizeAtom]
      | undefined | null | boolean _ | number _ | str _ | listV _
      | descV _ | compl _ _ => simp [generalizeAtom, normalizeAtom]
  | anyValue c =>
      cases c <;> simp [generalizeAtom, normalizeAtom]
  | desc fs => simp [generalizeAtom, normalizeAtom]
  | complN p ih => simp [generalizeAtom, normalizeAtom, ih]
  | complT => rfl
  | notPresent => rfl

/-- The join's bindings are atom-fixed: the cur part comes from the
    fixed input Γ, the gen part is the generalization image (fixed),
    notPresent is fixed. -/
theorem loopJoinEnv_atoms_fixed (η : HeapCallableTy) (Γ : TyEnv)
    (falls : Worlds) (xs : List «String»)
    (hΓ : ∀ (x : «String») (t : Ty), tyLookup Γ x = some t →
      ∀ a ∈ t, normalizeAtom η a = a) :
    ∀ (x : «String») (t : Ty),
      tyLookup (loopJoinEnv η Γ falls xs) x = some t →
      ∀ a ∈ t, normalizeAtom η a = a := by
  intro x t hlk
  rw [loopJoinEnv_eq, tyLookup_append] at hlk
  cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
  | none => rw [hJ] at hlk; exact hΓ x t hlk
  | some bind =>
      rw [hJ] at hlk
      have hpair : (x, bind) ∈ xs.filterMap (joinBinding η Γ falls) :=
        tyLookup_some_mem _ x bind hJ
      have hval : bind = eraseDups (VTy.notPresent :: (tyLookup Γ x).getD []
          ++ generalizeTy η ((falls.flatMap (fun u =>
            match tyLookup u.Γ x with
            | some t => [t]
            | none => [])).flatten)) := by
        obtain ⟨y, hy, hby⟩ := List.mem_filterMap.mp hpair
        have hby2 : joinBinding η Γ falls y = some (x, bind) := by
          simpa using hby
        simp only [joinBinding] at hby2
        injection hby2 with hbeq2
        injection hbeq2 with hxy hbeq3
        rw [hxy] at hbeq3
        exact hbeq3.symm
      rw [hval] at hlk
      injection hlk with htl
      intro a ha
      rw [← htl] at ha
      rcases (mem_eraseDups a _).mp ha with h
      rcases List.mem_cons.mp h with rfl | h'
      · rfl
      · rcases List.mem_append.mp h' with h2 | h2
        · cases hl' : tyLookup Γ x with
          | none => rw [hl'] at h2; exact absurd h2 (by simp)
          | some t0 =>
              have hget : (tyLookup Γ x).getD [] = t0 := by rw [hl']; rfl
              rw [hget] at h2
              exact hΓ x t0 hl' a h2
        · simp only [generalizeTy, mem_eraseDups, List.mem_map] at h2
          obtain ⟨b, -, hab⟩ := h2
          rw [← hab]
          exact genAtom_fixed_local η b

theorem joinRound_atoms_fixed {η : HeapCallableTy} {sigs : SigTable}
    {r : Ty} {body : List Instr} {writes : List «String»} {σ : List Ty}
    {Γ : TyEnv}
    (hΓ : WorldAtomsFixed η { η := η, Γ := Γ, σ := σ }) :
    WorldAtomsFixed η
      { η := η, Γ := joinRound η sigs r body writes σ Γ, σ := σ } := by
  obtain ⟨hΓ', hσ⟩ := hΓ
  refine ⟨?_, hσ⟩
  unfold joinRound
  split
  · next fb hfb => exact loopJoinEnv_atoms_fixed η Γ fb.falls writes hΓ'
  · next s why h => exact hΓ'

theorem iterRound_atoms_fixed {η : HeapCallableTy} {sigs : SigTable}
    {r : Ty} {body : List Instr} {writes : List «String»} {σ : List Ty}
    (Γ : TyEnv) (k : Nat)
    (h : WorldAtomsFixed η { η := η, Γ := Γ, σ := σ }) :
    WorldAtomsFixed η
      { η := η, Γ := iterRound (joinRound η sigs r body writes σ) k Γ,
        σ := σ } := by
  induction k with
  | zero => exact h
  | succ k ih => exact joinRound_atoms_fixed ih

/-- The generic join's bindings are anyT (all class atoms, fixed). -/
theorem genericJoinEnv_atoms_fixed (η : HeapCallableTy) (Γ : TyEnv)
    (ws : Worlds) (xs : List «String»)
    (hΓ : ∀ (x : «String») (t : Ty), tyLookup Γ x = some t →
      ∀ a ∈ t, normalizeAtom η a = a) :
    ∀ (x : «String») (t : Ty),
      tyLookup (genericJoinEnv η Γ ws xs) x = some t →
      ∀ a ∈ t, normalizeAtom η a = a := by
  intro x t hlk
  rw [genericJoinEnv, tyLookup_append] at hlk
  cases hJ : tyLookup (xs.map fun x' => (x', genericJoinBinding η Γ ws xs x')) x with
  | none => rw [hJ] at hlk; exact hΓ x t hlk
  | some bind =>
      rw [hJ] at hlk
      have hval : bind = anyT := by
        have hpair : (x, bind) ∈ xs.map fun x' => (x', genericJoinBinding η Γ ws xs x') :=
          tyLookup_some_mem _ x bind hJ
        simp only [List.mem_map] at hpair
        obtain ⟨x', hx', hbx⟩ := hpair
        injection hbx with hnxeq hbeq
        have : genericJoinBinding η Γ ws xs x = anyT := rfl
        exact this ▸ hbeq.symm ▸ rfl
      rw [hval] at hlk
      injection hlk with htl
      intro a ha
      rw [← htl] at ha
      simp only [anyT, anyOf, List.mem_map] at ha
      obtain ⟨c, -, rfl⟩ := ha
      rfl

/- ## THE SIG-TABLE FIXEDNESS (the one statement-level hypothesis
    the worlds-fixed induction needs).

    The checker's pushes are normalizeTy'd EXCEPT the kCall's step1
    arm, which pushes `complTy retj` — the SIG TABLE's declared
    payloads. The hypothesis below says those payloads are
    atom-fixed; every concrete table in the corpus satisfies it
    (their payloads are class atoms, langT/objT/anyT/booleans). -/

/-- The completion judgement's payloads are atom-fixed. -/
def PendingsFixed (η : HeapCallableTy) (cs : List Pending) : Prop :=
  ∀ pend ∈ cs, match pend with
    | .normal t => ∀ a ∈ t, normalizeAtom η a = a
    | .throw => True

/-- The sig table's declared payloads are atom-fixed (the params
    never enter the checker's worlds — only the judgement's
    payloads are pushed by the kCall arm). -/
def SigTableFixed (η : HeapCallableTy) (sigs : SigTable) : Prop :=
  ∀ (p : «String» × (List Ty × List Pending)), p ∈ sigs →
    PendingsFixed η p.2.2

/-- The complN-wrap preserves atom-fixedness. -/
theorem complN_atoms_fixed {η : HeapCallableTy} {a : VTy}
    (h : normalizeAtom η a = a) :
    normalizeAtom η (VTy.complN a) = VTy.complN a := by
  simp only [normalizeAtom]
  rw [h]

/-- complTy's atoms are fixed given the payloads' fixedness. -/
theorem complTy_atoms_fixed {η : HeapCallableTy} {cs : List Pending}
    (h : PendingsFixed η cs) : ∀ a ∈ complTy cs, normalizeAtom η a = a := by
  intro a ha
  unfold complTy at ha
  rcases List.mem_append.mp ha with h1 | h2
  · simp only [List.mem_flatten] at h1
    obtain ⟨l, hl, hal⟩ := h1
    simp only [List.mem_filterMap] at hl
    obtain ⟨pend, hpend, hpl⟩ := hl
    have hpendF := h pend hpend
    cases pend with
    | normal t =>
        injection hpl with hpl2
        rw [← hpl2] at hal
        rcases List.mem_map.mp hal with ⟨b, hb, hab⟩
        rw [← hab]
        exact complN_atoms_fixed (hpendF b hb)
    | throw => exact absurd hpl (by simp)
  · split at h2
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · cases h2'
    · cases h2

/-- primTys's output slots are atom-fixed (anyT and the boolean
    class). -/
theorem primTys_tout_fixed (η : HeapCallableTy) : ∀ (p : Prim) (tin tout : Ty),
    primTys p = some (tin, tout) → ∀ a ∈ tout, normalizeAtom η a = a := by
  intro p tin tout h a ha
  cases p with
  | pThrowC | pWrapC | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion
  | pPred _ _ =>
      exact absurd h (by simp [primTys])
  | pIsObj | pIsNotObj | pIsNotU | pIsU | pHasCall | pHasCtor | pNullOrUnd
  | pIsNull | pIsTrue | pIsFalse | pIsType _ | pHasField _ | pIsStr _ =>
      injection h with hp
      injection hp with _ h2
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      rfl
  | pDescField _ =>
      injection h with hp
      injection hp with _ h2
      rw [← h2] at ha
      simp only [anyT, anyOf, List.mem_map] at ha
      obtain ⟨c, -, rfl⟩ := ha
      rfl

/-- mopResult's payloads are atom-fixed (langT/objT/anyT/bool/null/
    the descriptor records — all class or desc atoms). -/
theorem mopResult_pendings_fixed (η : HeapCallableTy) (nm : «String») :
    PendingsFixed η (mopResult nm) := by
  intro pend hpend
  cases pend with
  | throw => exact True.intro
  | normal t =>
      intro a ha
      unfold mopResult at hpend
      split at hpend
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · rcases List.mem_cons.mp he with he2 | he2
          · exact absurd he2 (by simp)
          · exact absurd he2 (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · rcases List.mem_cons.mp he with he2 | he2
          · exact absurd he2 (by simp)
          · exact absurd he2 (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [objT, List.mem_cons, List.mem_singleton] at ha
          rcases ha with rfl | rfl | ha2
          · rfl
          · rfl
          · exact absurd ha2 (by simp)
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_append.mp ha with h | h
          · rcases List.mem_singleton.mp h with rfl
            rfl
          · simp only [objT, List.mem_cons, List.mem_singleton] at h
            rcases h with rfl | rfl | h2
            · rfl
            · rfl
            · exact absurd h2 (by simp)
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_singleton.mp ha with rfl
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_singleton.mp ha with rfl
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_singleton.mp ha with rfl
          rfl
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact absurd ha' (by simp)
        · rcases List.mem_cons.mp he with he2 | he2
          · injection he2 with hte
            subst hte
            rcases List.mem_cons.mp ha with rfl | ha'
            · rfl
            · exact absurd ha' (by simp)
          · rcases List.mem_cons.mp he2 with he3 | he3
            · injection he3 with hte
              subst hte
              rcases List.mem_singleton.mp ha with rfl
              rfl
            · exact absurd he3 (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [anyT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          rfl
        · rcases List.mem_cons.mp he with he2 | he2
          · exact absurd he2 (by simp)
          · exact absurd he2 (by simp)

/-- The general σ-replacement: the world's fixedness only needs
    the Γ (unchanged) and the new σ's atoms. -/
theorem worlds_fixed_σ_replace {η : HeapCallableTy} {w : World} {σ' : List Ty}
    (hfix : WorldAtomsFixed η w)
    (hσ' : ∀ s ∈ σ', ∀ a ∈ s, normalizeAtom η a = a) :
    WorldAtomsFixed η { w with σ := σ' } :=
  ⟨hfix.1, fun s hs => hσ' s hs⟩

/-- The bind + σ-replacement (the kSet shape). -/
theorem worlds_fixed_bind_σ {η : HeapCallableTy} {w : World}
    {x : «String»} {t : Ty} {σ' : List Ty}
    (hfix : WorldAtomsFixed η w)
    (ht : ∀ a ∈ t, normalizeAtom η a = a)
    (hσ' : ∀ s ∈ σ', ∀ a ∈ s, normalizeAtom η a = a) :
    WorldAtomsFixed η { w with Γ := (x, t) :: w.Γ, σ := σ' } :=
  ⟨fun y t' hlk => by
      have hlk2 : tyLookup ((x, t) :: w.Γ) y = some t' := hlk
      simp only [tyLookup] at hlk2
      split at hlk2
      · injection hlk2 with h3
        rw [← h3]
        exact ht
      · exact hfix.1 y t' hlk2,
    fun s hs => hσ' s hs⟩

/-- popTy's output stack stays inside the input. -/
theorem popTy_mem : ∀ (T : Ty) (σ σ' : List Ty),
    popTy T σ = some σ' → ∀ s ∈ σ', s ∈ σ := by
  intro T σ σ' h
  cases σ with
  | nil => exact absurd h (by simp [popTy])
  | cons ts σ0 =>
      simp only [popTy] at h
      split at h
      · injection h with h2
        rw [← h2]
        exact fun s hs => List.mem_cons_of_mem _ hs
      · exact absurd h (by simp)

/-- popTyN's output stack stays inside the input. -/
theorem popTyN_mem : ∀ (n : Nat) (T : Ty) (σ σ' : List Ty),
    popTyN n T σ = some σ' → ∀ s ∈ σ', s ∈ σ := by
  intro n
  induction n with
  | zero =>
      intro T σ σ' h
      injection h with h2
      rw [← h2]
      exact fun s hs => hs
  | succ n ih =>
      intro T σ σ' h
      simp only [popTyN] at h
      cases hp : popTy T σ with
      | none => rw [hp] at h; exact absurd h (by simp)
      | some σ1 =>
          rw [hp] at h
          exact fun s hs => popTy_mem T σ σ1 hp s (ih T σ1 σ' h s hs)

/-- popAObj's output stack stays inside the input. -/
theorem popAObj_mem : ∀ (σ σ' : List Ty),
    popAObj σ = some σ' → ∀ s ∈ σ', s ∈ σ := by
  intro σ σ' h
  unfold popAObj at h
  cases h1 : popA (VTy.anyValue (Ctor.obj Bool.true)) σ with
  | none =>
      rw [h1] at h
      cases h2 : popA (VTy.anyValue (Ctor.obj Bool.false)) σ with
      | none => rw [h2] at h; exact absurd h (by simp)
      | some σ'' =>
          rw [h2] at h
          injection h with h3
          rw [← h3]
          exact popTy_mem _ _ _ h2
  | some σ'' =>
      rw [h1] at h
      injection h with h3
      rw [← h3]
      exact popTy_mem _ _ _ h1

/-- complNormals's atoms are the input's own complN atoms. -/
theorem complNormals_mem : ∀ (t : Ty) (a : VTy),
    a ∈ complNormals t → a ∈ t := by
  intro t a ha
  simp only [complNormals, List.mem_filterMap] at ha
  obtain ⟨b, hb, hbm⟩ := ha
  cases b with
  | complN p =>
      injection hbm with hbm2
      rw [← hbm2]
      exact hb
  | isValue v | anyValue c | desc fs | complT | notPresent =>
      exact absurd hbm (by simp)

/-- bareSlot's atoms are the input's own bare atoms. -/
theorem bareSlot_mem : ∀ (t : Ty) (wt : Ty),
    bareSlot t = some wt → ∀ b ∈ wt, b ∈ t := by
  intro t
  induction t with
  | nil =>
      intro wt h
      injection h with h2
      rw [← h2]
      intro b hb
      exact absurd hb (by simp)
  | cons a t0 ih =>
      intro wt h b hb
      simp only [bareSlot] at h
      split at h
      · cases hu : bareSlot t0 with
        | none => rw [hu] at h; exact absurd h (by simp)
        | some ps =>
            rw [hu] at h
            injection h with h2
            rw [← h2] at hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih ps hu b hb')
      · exact absurd h (by simp)

/-- unwrapSlot's payloads come from the input's complN atoms. -/
theorem unwrapSlot_mem : ∀ (t : Ty) (ps : Ty),
    unwrapSlot t = some ps → ∀ a ∈ ps, VTy.complN a ∈ t := by
  intro t
  induction t with
  | nil =>
      intro ps h
      injection h with h2
      rw [← h2]
      intro a ha
      exact absurd ha (by simp)
  | cons b t0 ih =>
      intro ps h a ha
      cases b with
      | complN p =>
          simp only [unwrapSlot] at h
          cases hu : unwrapSlot t0 with
          | none => rw [hu] at h; exact absurd h (by simp)
          | some ps0 =>
              rw [hu] at h
              injection h with h2
              rw [← h2] at ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih ps0 hu a ha')
      | isValue v | anyValue c | desc fs | complT | notPresent =>
          exact absurd h (by simp [unwrapSlot])

/-- sigFind's output is a member of the table (up to the pair). -/
theorem sigFind_mem : ∀ (sigs : SigTable) (f : «String») (pr : List Ty × List Pending),
    sigFind sigs f = some pr → ∃ p ∈ sigs, p.2 = pr := by
  intro sigs
  induction sigs with
  | nil => intro f pr h; exact absurd h (by simp [sigFind])
  | cons p sigs0 ih =>
      intro f pr h
      simp only [sigFind] at h
      split at h
      · injection h with h2
        rw [← h2]
        exact ⟨p, List.mem_cons_self .., rfl⟩
      · obtain ⟨p', hp', hpe⟩ := ih f pr h
        exact ⟨p', List.mem_cons_of_mem _ hp', hpe⟩

/-- The kCall's judgement's fixedness from the table's. -/
theorem sigFind_fixed {sigs : SigTable} {f : «String»} {pr : List Ty × List Pending}
    (hsf : sigFind sigs f = some pr) (η : HeapCallableTy)
    (hsig : SigTableFixed η sigs) : PendingsFixed η pr.2 := by
  obtain ⟨p, hp, hpe⟩ := sigFind_mem sigs f pr hsf
  have h := hsig p hp
  rw [show p.2 = pr from hpe] at h
  exact h

/-- THE STEP1 WORLDS-FIXED: step1's pushed slots are fixed — the
    prims' outputs (anyT/bool), the kMkList/kNewSlot constants, the
    kTest/kUnwrap recombinations of the input slot, and the kCall's
    complTy retj via the SIG TABLE hypothesis. -/
theorem step1_worlds_fixed (η : HeapCallableTy) (sigs : SigTable) (i : Instr)
    (w : World) (hsig : SigTableFixed η sigs) (hfix : WorldAtomsFixed η w) :
    ∀ u ∈ (step1 sigs i w).getD [], WorldAtomsFixed η u := by
  intro u hu
  cases i with
  | kPrim1 p =>
      have hkey : ∀ (tin tout : Ty), primTys p = some (tin, tout) →
          ∀ a ∈ tout, normalizeAtom η a = a :=
        fun tin tout hpt => primTys_tout_fixed η p tin tout hpt
      cases hp : primTys p with
      | none =>
          cases p with
          | pWrapC =>
              simp only [step1] at hu
              cases hσ : w.σ with
              | nil => rw [hσ] at hu; exact absurd hu (by simp)
              | cons t σ' =>
                  rw [hσ] at hu
                  simp only at hu
                  split at hu
                  · rcases List.mem_singleton.mp hu with rfl
                    exact worlds_fixed_σ_replace hfix
                      (fun s' hs' => hfix.2 s' (by rw [hσ]; exact hs'))
                  · cases hb : bareSlot t with
                    | none => rw [hb] at hu; exact absurd hu (by simp)
                    | some wt =>
                        rw [hb] at hu
                        rcases List.mem_singleton.mp hu with rfl
                        exact worlds_fixed_σ_replace hfix
                          (fun s' hs' a ha => by
                            rcases List.mem_cons.mp hs' with h | h
                            · rw [h] at ha
                              simp only [List.mem_map] at ha
                              obtain ⟨b, hb2, hab⟩ := ha
                              rw [← hab]
                              exact complN_atoms_fixed
                                (hfix.2 t (by rw [hσ]; exact List.mem_cons_self ..) b
                                  (bareSlot_mem t wt hb b hb2))
                            · exact hfix.2 s'
                                (by rw [hσ]; exact List.mem_cons_of_mem _ h) a ha)
          | pThrowC =>
              simp only [step1] at hu
              cases hσ : w.σ with
              | nil => rw [hσ] at hu; exact absurd hu (by simp)
              | cons t σ' =>
                  rw [hσ] at hu
                  simp only at hu
                  rcases List.mem_singleton.mp hu with rfl
                  exact worlds_fixed_σ_replace hfix
                    (fun s' hs' a ha => by
                      rcases List.mem_cons.mp hs' with h | h
                      · rw [h] at ha
                        rcases List.mem_singleton.mp ha with rfl
                        rfl
                      · exact hfix.2 s'
                          (by rw [hσ]; exact List.mem_cons_of_mem _ h) a ha)
          | pIsObj | pIsNotObj | pIsNotU | pIsU | pHasCall | pHasCtor | pNullOrUnd
          | pIsNull | pIsTrue | pIsFalse | pIsType _ | pHasField _ | pIsStr _
          | pDescField _ | pPred _ _ | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion =>
              simp only [step1, hp] at hu
              rcases List.mem_singleton.mp hu with rfl
              exact hfix
      | some tt =>
          obtain ⟨tin, tout⟩ := tt
          cases p with
          | pWrapC => exact absurd hp (by simp [primTys])
          | pThrowC => exact absurd hp (by simp [primTys])
          | pIsObj | pIsNotObj | pIsNotU | pIsU | pHasCall | pHasCtor | pNullOrUnd
          | pIsNull | pIsTrue | pIsFalse | pIsType _ | pHasField _ | pIsStr _
          | pDescField _ | pPred _ _ | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion =>
              simp only [step1, hp] at hu
              cases hσ : w.σ with
              | nil => rw [hσ] at hu; exact absurd hu (by intro hc; cases hc)
              | cons ts σ' =>
                  rw [hσ] at hu
                  simp only [popTy] at hu
                  by_cases htm : tmoves ts tin = true
                  · rw [if_pos htm] at hu
                    rcases List.mem_singleton.mp hu with rfl
                    exact worlds_fixed_σ_replace hfix
                      (fun s' hs' a ha => by
                        rcases List.mem_cons.mp hs' with h | h
                        · rw [h] at ha
                          exact hkey tin tout hp a ha
                        · exact hfix.2 s'
                            (by rw [hσ]; exact List.mem_cons_of_mem _ h) a ha)
                  · rw [if_neg htm] at hu
                    exact absurd hu (by intro hc; cases hc)
  | kCall f n =>
      simp only [step1] at hu
      cases hsf : sigFind sigs f with
      | none => rw [hsf] at hu; exact absurd hu (by simp)
      | some pr =>
          obtain ⟨ps, retj⟩ := pr
          rw [hsf] at hu
          simp only at hu
          cases hlen : (ps.length == n) || (ps.length == n + 1) with
          | false => rw [hlen] at hu; exact absurd hu (by intro hc; cases hc)
          | true =>
              rw [hlen] at hu
              cases hpa : popArgs (if ps.length == n then ps else ps.take n) w.σ with
              | false => rw [hpa] at hu; exact absurd hu (by intro hc; cases hc)
              | true =>
                  rw [hpa] at hu
                  rcases List.mem_singleton.mp hu with rfl
                  exact worlds_fixed_σ_replace hfix
                    (fun s' hs' a ha => by
                      rcases List.mem_cons.mp hs' with h | h
                      · rw [h] at ha
                        exact complTy_atoms_fixed
                          (sigFind_fixed hsf η hsig) a ha
                      · exact hfix.2 s' (List.mem_of_mem_drop h) a ha)
  | kSet x =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by simp)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          rcases List.mem_singleton.mp hu with rfl
          exact worlds_fixed_bind_σ hfix
            (fun a ha => hfix.2 t (by rw [hσ]; exact List.mem_cons_self ..) a ha)
            (fun s' hs' => hfix.2 s' (by rw [hσ]; exact List.mem_cons_of_mem _ hs'))
  | kPop =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by simp)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          rcases List.mem_singleton.mp hu with rfl
          exact worlds_fixed_σ_replace hfix
            (fun s' hs' => hfix.2 s' (by rw [hσ]; exact List.mem_cons_of_mem _ hs'))
  | kTest =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by intro hc; cases hc)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          by_cases hco : complOnly t = true
          · rw [if_pos hco] at hu
            cases hcn : complNormals t with
            | nil =>
                cases hcht : complHasThrow t with
                | false =>
                    simp only [hcn, hcht, List.nil_append] at hu
                    exact absurd hu (by intro hc; cases hc)
                | true =>
                    simp only [hcn, hcht, List.nil_append] at hu
                    rcases List.mem_singleton.mp hu with rfl
                    exact worlds_fixed_σ_replace hfix
                      (fun s' hs' a ha => by
                        rcases List.mem_cons.mp hs' with h2 | h2
                        · rw [h2] at ha
                          rcases List.mem_singleton.mp ha with rfl
                          rfl
                        · rcases List.mem_cons.mp h2 with h3 | h3
                          · rw [h3] at ha
                            rcases List.mem_singleton.mp ha with rfl
                            rfl
                          · exact hfix.2 s'
                              (by rw [hσ]; exact List.mem_cons_of_mem _ h3) a ha)
            | cons n0 ns =>
                simp only [hcn, List.cons_append, List.nil_append] at hu
                rcases List.mem_cons.mp hu with rfl | h'
                · exact worlds_fixed_σ_replace hfix
                    (fun s' hs' a ha => by
                      rcases List.mem_cons.mp hs' with h2 | h2
                      · rw [h2] at ha
                        rcases List.mem_singleton.mp ha with rfl
                        rfl
                      · rcases List.mem_cons.mp h2 with h3 | h3
                        · rw [h3] at ha
                          exact hfix.2 t (by rw [hσ]; exact List.mem_cons_self ..) a
                            (complNormals_mem t a (by rw [hcn]; exact ha))
                        · exact hfix.2 s'
                            (by rw [hσ]; exact List.mem_cons_of_mem _ h3) a ha)
                · cases hcht : complHasThrow t with
                  | false => simp only [hcht] at h'; exact absurd h' (by simp)
                  | true =>
                      simp only [hcht] at h'
                      rcases List.mem_singleton.mp h' with rfl
                      exact worlds_fixed_σ_replace hfix
                        (fun s' hs' a ha => by
                          rcases List.mem_cons.mp hs' with h2 | h2
                          · rw [h2] at ha
                            rcases List.mem_singleton.mp ha with rfl
                            rfl
                          · rcases List.mem_cons.mp h2 with h3 | h3
                            · rw [h3] at ha
                              rcases List.mem_singleton.mp ha with rfl
                              rfl
                            · exact hfix.2 s'
                                (by rw [hσ]; exact List.mem_cons_of_mem _ h3) a ha)
          · rw [if_neg hco] at hu
            exact absurd hu (by intro hc; cases hc)
  | kUnwrap =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by simp)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          cases huw : unwrapSlot t with
          | none => rw [huw] at hu; exact absurd hu (by simp)
          | some ps =>
              rw [huw] at hu
              rcases List.mem_singleton.mp hu with rfl
              exact worlds_fixed_σ_replace hfix
                (fun s' hs' a ha => by
                  rcases List.mem_cons.mp hs' with h2 | h2
                  · rw [h2] at ha
                    have hmem := unwrapSlot_mem t ps huw a ha
                    have hc : normalizeAtom η (VTy.complN a) = VTy.complN a :=
                      hfix.2 t (by rw [hσ]; exact List.mem_cons_self ..)
                        (VTy.complN a) hmem
                    injection hc with _
                  · exact hfix.2 s'
                      (by rw [hσ]; exact List.mem_cons_of_mem _ h2) a ha)
  | kIMeth nm n =>
      simp only [step1] at hu
      cases hlen : mopArity nm == some n with
      | false => rw [hlen] at hu; exact absurd hu (by intro hc; cases hc)
      | true =>
          rw [hlen] at hu
          cases hpn : popTyN n anyT w.σ with
        | none => rw [hpn] at hu; exact absurd hu (by intro hc; cases hc)
        | some σ1 =>
            rw [hpn] at hu
            simp only at hu
            cases hpa : popAObj σ1 with
            | none => rw [hpa] at hu; exact absurd hu (by intro hc; cases hc)
            | some σ2 =>
                rw [hpa] at hu
                simp only at hu
                rcases List.mem_singleton.mp hu with rfl
                exact worlds_fixed_σ_replace hfix
                  (fun s' hs' a ha => by
                    rcases List.mem_cons.mp hs' with h2 | h2
                    · rw [h2] at ha
                      exact complTy_atoms_fixed (mopResult_pendings_fixed η nm) a ha
                    · exact hfix.2 s' (popTyN_mem n anyT w.σ σ1 hpn s'
                        (popAObj_mem _ _ hpa s' h2)) a ha)
  | kMkList n =>
      simp only [step1] at hu
      cases hpn : popTyN n anyT w.σ with
      | none => rw [hpn] at hu; exact absurd hu (by simp)
      | some σ1 =>
          rw [hpn] at hu
          rcases List.mem_singleton.mp hu with rfl
          exact worlds_fixed_σ_replace hfix
            (fun s' hs' a ha => by
              rcases List.mem_cons.mp hs' with h2 | h2
              · rw [h2] at ha
                rcases List.mem_singleton.mp ha with rfl
                rfl
              · exact hfix.2 s' (popTyN_mem n anyT w.σ σ1 hpn s' h2) a ha)
  | kNewSlot sn =>
      simp only [step1] at hu
      cases hsn : slotOfName sn with
      | none => rw [hsn] at hu; exact absurd hu (by simp)
      | some ord =>
          rw [hsn] at hu
          cases hpt : popTy anyT w.σ with
          | none => rw [hpt] at hu; exact absurd hu (by simp)
          | some σ1 =>
              rw [hpt] at hu
              rcases List.mem_singleton.mp hu with rfl
              exact worlds_fixed_σ_replace hfix
                (fun s' hs' a ha => by
                  rcases List.mem_cons.mp hs' with h2 | h2
                  · rw [h2] at ha
                    simp only [objT, List.mem_cons, List.mem_singleton] at ha
                    rcases ha with rfl | rfl | h4
                    · rfl
                    · rfl
                    · exact absurd h4 (by simp)
                  · exact hfix.2 s' (popTy_mem _ _ _ hpt s' h2) a ha)
  | kRet | kIte _ _ | kAssert | kEval _ | kTestVar _ _ | kRepeatWhile _ _
  | kRepeatTest _ _ | kForStart _ _ | kForBody _ _ _ =>
      simp only [step1] at hu
      rcases List.mem_singleton.mp hu with rfl
      exact hfix

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-! ## THE LIST-CLEANLINESS LAYER (the mixed-atom restructure's
invariant — MixedAtomCounterexample's documented fix).

The kForStart's mixed atom (the refined's CONCRETE list vs the
coarse's ANY-LIST class) is FALSE over the arbitrary refined
worlds: a completion-element list is atomCov-covered (the
coverage matches the LIST's tag only) and its concrete simulation
binds the loop variable to atoms the while-trick's lattice cannot
cover. The fix: the refined world's list atoms must carry only
anyT-coverable elements — exactly what typeOfE's list-const row
already guarantees on the reachable pushes (`vs.all (fun v =>
tmoves [typeOfV v] anyT)`) and what the kMkList/kIMeth pushes
never violate (they produce the class / the complN-wrapped
forms). The invariant below is carried through checkSeq's falls
(the same shape as WorldAtomsFixed). -/

/-- A single atom's cleanliness: list atoms carry only
    anyT-coverable elements; complN atoms carry the invariant into
    their payload (the unwrap/payloadOf paths extract the inner, so
    the wrap must remember it). -/
def AtomClean : VTy → Prop
  | .isValue (.listV vs) => ∀ v ∈ vs, tmoves [typeOfV v] anyT = true
  | .complN p => AtomClean p
  | _ => True

/-- A slot's atoms are clean: list atoms carry only anyT-coverable
    elements; complN wraps remember their payload's cleanliness. -/
def SlotListClean (t : Ty) : Prop :=
  ∀ a ∈ t, AtomClean a

theorem atomClean_slotListClean {a : VTy} (h : AtomClean a) : SlotListClean [a] := by
  intro z hz
  rcases List.mem_singleton.mp hz with rfl
  exact h

/-- The generalize's output is ALWAYS clean: it never emits a bare
    list atom (the noList), and its complN wraps recurse into
    images of the same property. -/
theorem genAtom_out_clean {η : HeapCallableTy} : ∀ (b : VTy),
    AtomClean (generalizeAtom η b) := by
  intro b
  induction b with
  | isValue v =>
      cases v with
      | obj loc => exact True.intro
      | listV vs => exact True.intro
      | undefined | null | boolean _ | number _ | str _ | descV _
      | compl _ _ => exact True.intro
  | complN p ih => exact ih
  | anyValue c | desc _ | complT | notPresent => exact True.intro

/-- An environment's bindings' list atoms carry only
    anyT-coverable elements. -/
def EnvListClean (Γ : TyEnv) : Prop :=
  ∀ (x : «String») (t : Ty), tyLookup Γ x = some t → SlotListClean t

/-- A world's Γ- and σ-bindings' list atoms carry only
    anyT-coverable elements. -/
def WorldListClean (w : World) : Prop :=
  EnvListClean w.Γ ∧ ∀ t ∈ w.σ, SlotListClean t

/-- The sig table's declared payloads' list atoms carry only
    anyT-coverable elements (the kUnwrap's bare-payload pushes). -/
def PendingsListClean (cs : List Pending) : Prop :=
  ∀ pend ∈ cs, match pend with
  | .normal t => SlotListClean t
  | .throw => True

def SigTableListClean (sigs : SigTable) : Prop :=
  ∀ p ∈ sigs, PendingsListClean p.2.2

/-- The Γ-push of a clean binding preserves EnvListClean. -/
theorem envListClean_cons {Γ : TyEnv} {x : «String»} {t : Ty}
    (h : EnvListClean Γ) (ht : SlotListClean t) :
    EnvListClean ((x, t) :: Γ) := by
  intro y t' hlk
  simp only [tyLookup] at hlk
  split at hlk
  · next hxy =>
      injection hlk with hlk2
      rw [← hlk2]
      exact ht
  · exact h y t' hlk

/-- The σ-push of a clean slot preserves the world's cleanliness. -/
theorem worldListClean_σ_cons {w : World} {t : Ty}
    (h : WorldListClean w) (ht : SlotListClean t) :
    WorldListClean { w with σ := t :: w.σ } :=
  ⟨h.1, by
    intro s hs
    rcases List.mem_cons.mp hs with h' | h'
    · rw [h']; exact ht
    · exact h.2 s h'⟩

/-- The tail-σ world stays clean. -/
theorem worldListClean_tail {w : World} {t : Ty} {σ' : List Ty}
    (h : WorldListClean w) (hσ : w.σ = t :: σ') :
    WorldListClean { w with σ := σ' } := by
  refine ⟨h.1, ?_⟩
  intro s hs
  exact h.2 s (by rw [hσ]; exact List.mem_cons_of_mem _ hs)

/-- The Γ+σ-push of clean bindings/slots. -/
theorem worldListClean_cons {w : World} {x : «String»} {t s : Ty}
    (h : WorldListClean w) (ht : SlotListClean t) (hs : SlotListClean s) :
    WorldListClean { w with Γ := (x, t) :: w.Γ, σ := s :: w.σ } :=
  ⟨envListClean_cons h.1 ht, by
    intro z hz
    rcases List.mem_cons.mp hz with h' | h'
    · rw [h']; exact hs
    · exact h.2 z h'⟩

/-- mergeTC preserves the falls' list-cleanliness. -/
theorem mergeTC_list_clean (a b : TCResult)
    (ha : ∀ v ∈ fallsOf a, WorldListClean v)
    (hb : ∀ v ∈ fallsOf b, WorldListClean v) :
    ∀ v ∈ fallsOf (mergeTC a b), WorldListClean v := by
  cases a with
  | reject s why => intro v hv; exact absurd hv (by simp [fallsOf, mergeTC])
  | flows fa =>
      cases b with
      | reject s why => intro v hv; exact absurd hv (by simp [fallsOf, mergeTC])
      | flows fb =>
          intro v hv
          simp only [mergeTC, fallsOf, List.mem_append] at hv
          rcases hv with h | h
          · exact ha v h
          · exact hb v h

/-- The seeded fork-fold preserves the falls' list-cleanliness. -/
theorem foldl_mergeTC_list_clean {α : Type}
    (ws : List α) (f : α → TCResult) (seed : TCResult)
    (hseed : ∀ v ∈ fallsOf seed, WorldListClean v)
    (hf : ∀ a ∈ ws, ∀ v ∈ fallsOf (f a), WorldListClean v) :
    ∀ v ∈ fallsOf (ws.foldl (fun acc a => mergeTC acc (f a)) seed),
      WorldListClean v := by
  induction ws generalizing seed with
  | nil => intro v hv; exact hseed v hv
  | cons a ws' ih =>
      intro v hv
      refine ih (mergeTC seed (f a)) ?_ ?_ v hv
      · exact mergeTC_list_clean seed (f a) hseed
          (hf a (List.mem_cons_self ..))
      · intro b hb
        exact hf b (List.mem_cons.mpr (Or.inr hb))

/-- The generalization never outputs a bare list atom
    (isValue (listV) lifts to the anyValue .list CLASS). -/
theorem genAtom_noList {η : HeapCallableTy} : ∀ (a : VTy) (vs : List JSValue),
    generalizeAtom η a ≠ .isValue (.listV vs) := by
  intro a vs hc
  cases a with
  | isValue v =>
      cases v with
      | listV vs2 => exact VTy.noConfusion hc
      | undefined | null | boolean _ | number _ | str _ | obj _
      | descV _ | compl _ _ => exact VTy.noConfusion hc
  | complN q => exact VTy.noConfusion hc
  | anyValue c => exact VTy.noConfusion hc
  | desc fs => exact VTy.noConfusion hc
  | complT => exact VTy.noConfusion hc
  | notPresent => exact VTy.noConfusion hc

theorem genTy_noList {η : HeapCallableTy} : ∀ (t : Ty),
    ∀ a ∈ generalizeTy η t, ∀ vs : List JSValue, a ≠ .isValue (.listV vs) := by
  intro t a ha vs
  simp only [generalizeTy, mem_eraseDups, List.mem_map] at ha
  obtain ⟨b, hb, hab⟩ := ha
  intro hc
  rw [← hab] at hc
  exact genAtom_noList b vs hc

/-- The join's bindings stay list-clean: the cur part from the
    input Γ, the gen part is the generalization image (no bare
    list atoms), notPresent is vacuous. -/
theorem loopJoinEnv_list_clean {η : HeapCallableTy} {Γ : TyEnv} {falls : Worlds}
    {xs : List «String»} (hΓ : EnvListClean Γ) :
    EnvListClean (loopJoinEnv η Γ falls xs) := by
  intro x t hlk
  rw [loopJoinEnv_eq, tyLookup_append] at hlk
  cases hJ : tyLookup (xs.filterMap (joinBinding η Γ falls)) x with
  | none => rw [hJ] at hlk; exact hΓ x t hlk
  | some bind =>
      rw [hJ] at hlk
      intro a ha
      have hbind : bind = eraseDups (VTy.notPresent ::
          (tyLookup Γ x).getD [] ++ generalizeTy η ((falls.flatMap (fun u =>
            match tyLookup u.Γ x with
            | some t => [t]
            | none => [])).flatten)) := by
        obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp
          (tyLookup_some_mem _ x bind hJ)
        have hfy2 : joinBinding η Γ falls y = some (x, bind) := by simpa using hfy
        simp only [joinBinding] at hfy2
        injection hfy2 with hp
        injection hp with hxy hpair
        rw [hxy] at hpair
        rw [hpair]
      injection hlk with htb
      rw [← htb] at ha
      rw [hbind] at ha
      rcases List.mem_cons.mp ((mem_eraseDups a _).mp ha) with rfl | h2
      · exact True.intro
      · rcases List.mem_append.mp h2 with h3 | h3
        · cases hl : tyLookup Γ x with
          | none =>
              rw [hl] at h3
              simp only [Option.getD] at h3
              exact absurd h3 (by simp)
          | some t2 =>
              have hget : (tyLookup Γ x).getD [] = t2 := by rw [hl]; rfl
              rw [hget] at h3
              exact hΓ x t2 hl a h3
        · rcases List.mem_map.mp ((mem_eraseDups a _).mp h3) with ⟨b, hb, hab⟩
          rw [← hab]
          exact genAtom_out_clean b
/- The round's env-cleanliness: the joinRound preserves the
    EnvListClean (the flows-branch is the join's preservation,
    the reject-branch is the identity). -/
theorem joinRound_envClean {η : HeapCallableTy} {sigs : SigTable} {r : Ty}
    {body : List Instr} {writes : List «String»} {σ : List Ty} {Γ : TyEnv}
    (hΓ : EnvListClean Γ) :
    EnvListClean (joinRound η sigs r body writes σ Γ) := by
  unfold joinRound
  split
  · next fb hfb => exact loopJoinEnv_list_clean (η := η) hΓ
  · next s why h => exact hΓ

/-- The iteration's env-cleanliness: k rounds of the joinRound
    preserve the EnvListClean (the induction on the count). -/
theorem iterRound_envClean {η : HeapCallableTy} {sigs : SigTable} {r : Ty}
    {body : List Instr} {writes : List «String»} {σ : List Ty}
    (Γ : TyEnv) (k : Nat) :
    EnvListClean Γ →
    EnvListClean (iterRound (joinRound η sigs r body writes σ) k Γ) := by
  intro h
  induction k with
  | zero => exact h
  | succ k ih => exact joinRound_envClean ih

/-- normalizeAtom preserves the atom's cleanliness (the obj-lift
    turns values into classes; lists pass through). -/
theorem normalizeAtom_clean {η : HeapCallableTy} :
    ∀ (a : VTy), AtomClean a → AtomClean (normalizeAtom η a) := by
  intro a
  induction a with
  | isValue v =>
      cases v with
      | obj loc => intro _; exact True.intro
      | listV vs => intro h; exact h
      | undefined | null | boolean _ | number _ | str _ | descV _
      | compl _ _ => intro _; exact True.intro
  | complN p ih => intro h; exact ih h
  | anyValue c | desc _ | complT | notPresent => intro _; exact True.intro

theorem normalizeTy_list_clean {η : HeapCallableTy} {S : Ty}
    (h : SlotListClean S) : SlotListClean (normalizeTy η S) := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
  exact normalizeAtom_clean b (h b hb)

/-- markThrow only flips the throws flag — falls unchanged. -/
theorem markThrow_list_clean (sigs : SigTable) (ex : Expr) (res : TCResult)
    (h : ∀ u ∈ fallsOf res, WorldListClean u) :
    ∀ u ∈ fallsOf (markThrow sigs ex res), WorldListClean u := by
  cases res with
  | reject s why => intro u hu; exact absurd hu (by simp [fallsOf, markThrow])
  | flows fs =>
      intro u hu
      simp only [markThrow, fallsOf] at hu
      exact h u hu

/-- markDebt only prepends an assume — falls unchanged. -/
theorem markDebt_list_clean (why : «String») (res : TCResult)
    (h : ∀ u ∈ fallsOf res, WorldListClean u) :
    ∀ u ∈ fallsOf (markDebt why res), WorldListClean u := by
  cases res with
  | reject s why' => intro u hu; exact absurd hu (by simp [fallsOf, markDebt])
  | flows fs =>
      intro u hu
      simp only [markDebt, fallsOf] at hu
      exact h u hu

/-- forkTC preserves the falls' list-cleanliness. -/
theorem fork_list_clean (site : Instr) (ws : Worlds) (k : World → TCResult)
    (h : ∀ u ∈ ws, ∀ v ∈ fallsOf (k u), WorldListClean v) :
    ∀ v ∈ fallsOf (forkTC site ws k), WorldListClean v := by
  cases ws with
  | nil => intro v hv; exact absurd hv (by simp [fallsOf, forkTC])
  | cons u ws' =>
      intro v hv
      exact foldl_mergeTC_list_clean (u :: ws') (fun u' => k u') noFlows
        (by intro v' hv'; exact absurd hv' (by simp [fallsOf, noFlows])) h v hv

/-- meetAtom's result is always one of its inputs. -/
theorem meetAtom_eq_mem : ∀ (a b m : VTy), meetAtom a b = some m → m = a ∨ m = b := by
  intro a b m h
  unfold meetAtom at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals first
    | (injection h with h2; exact Or.inl h2.symm)
    | (injection h with h2; exact Or.inr h2.symm)
    | (exact absurd h (by simp))

/-- meetTy's atoms come from S or T. -/
theorem meetTy_mem {S T : Ty} {m : VTy} (h : m ∈ meetTy S T) : m ∈ S ∨ m ∈ T := by
  simp only [meetTy, List.mem_flatMap] at h
  rcases h with ⟨a, ha, hinner⟩
  rcases hinner with ⟨b, hb, hm⟩
  cases hmeet : meetAtom a b with
  | none => rw [hmeet] at hm; exact absurd hm (by simp)
  | some m' =>
      rw [hmeet] at hm
      rcases List.mem_singleton.mp hm with rfl
      rcases meetAtom_eq_mem a b m hmeet with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr hb

theorem meetTy_clean {S T : Ty} (hS : SlotListClean S) (hT : SlotListClean T) :
    SlotListClean (meetTy S T) := by
  intro m hm
  rcases meetTy_mem hm with h | h
  · exact hS m h
  · exact hT m h

/-- removeAtom's outputs are booleans or the input atom. -/
theorem removeAtom_clean {a : VTy} {T : Ty} {m : VTy}
    (ha : AtomClean a) (h : m ∈ removeAtom a T) : AtomClean m := by
  simp only [removeAtom] at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals first
    | (rcases List.mem_singleton.mp h with rfl; exact True.intro)
    | (rcases List.mem_singleton.mp h with rfl; exact ha)
    | (cases h)

theorem removeTy_clean {S T : Ty} (hS : SlotListClean S) :
    SlotListClean (removeTy S T) := by
  intro m hm
  simp only [removeTy, List.mem_flatMap] at hm
  rcases hm with ⟨a, ha, hr⟩
  exact removeAtom_clean (hS a ha) hr

/-- split1's worlds stay list-clean: the split bindings are
    meets/removes of the Γ-binding with the (clean) test type. -/
theorem split1_list_clean (x : «String») (T : Ty) (w : World)
    (hT : SlotListClean T) (h : WorldListClean w) :
    ∀ u ∈ split1 x T w, WorldListClean u := by
  intro u hu
  simp only [split1] at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      rcases List.mem_append.mp hu with hmem | hmem
      · cases hm : meetTy S T with
        | nil => rw [hm] at hmem; exact absurd hmem (by simp)
        | cons m' ms =>
            rw [hm] at hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · subst heq
              exact worldListClean_cons h
                (by rw [← hm]; exact meetTy_clean (h.1 x S hl) hT)
                (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)
            · exact absurd htl (by simp)
      · cases hm : removeTy S T with
        | nil => rw [hm] at hmem; exact absurd hmem (by simp)
        | cons m' ms =>
            rw [hm] at hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · subst heq
              exact worldListClean_cons h
                (by rw [← hm]; exact removeTy_clean (h.1 x S hl))
                (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)
            · exact absurd htl (by simp)

/-- splitP1's worlds stay list-clean (the singleton bindings). -/
theorem splitP1_list_clean (x : «String») (dec : VTy → Bool) (w : World)
    (h : WorldListClean w) :
    ∀ u ∈ splitP1 x dec w, WorldListClean u := by
  intro u hu
  simp only [splitP1] at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      rcases List.mem_flatMap.mp hu with ⟨a, ha, hu'⟩
      simp only [splitP1At] at hu'
      rcases List.mem_singleton.mp hu' with rfl
      exact worldListClean_cons h (atomClean_slotListClean (h.1 x S hl a ha))
        (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)

/-- splitP1Und's worlds stay list-clean. -/
theorem splitP1Und_list_clean (x : «String») (b : Bool) (dec : VTy → Bool)
    (w : World) (h : WorldListClean w) :
    ∀ u ∈ splitP1Und x b dec w, WorldListClean u := by
  intro u hu
  simp only [splitP1Und] at hu
  cases hl : tyLookup w.Γ x with
  | none => rw [hl] at hu; exact absurd hu (by simp)
  | some S =>
      rw [hl] at hu
      rcases List.mem_flatMap.mp hu with ⟨a, ha, hu'⟩
      cases a with
      | anyValue c =>
          cases c with
          | desc =>
              rcases List.mem_cons.mp hu' with heq | htl
              · subst heq
                exact worldListClean_cons h
                  (atomClean_slotListClean (h.1 x S hl (.anyValue .desc) ha))
                  (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)
              · rcases List.mem_singleton.mp htl with rfl
                exact worldListClean_cons h
                  (atomClean_slotListClean (h.1 x S hl (.anyValue .desc) ha))
                  (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)
          | undef | null | bool | num | str | list | obj _ =>
              simp only [splitP1At] at hu'
              rcases List.mem_singleton.mp hu' with rfl
              exact worldListClean_cons h
                (atomClean_slotListClean (h.1 x S hl _ ha))
                (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)
      | isValue v | desc _ | complN _ | complT | notPresent =>
          simp only [splitP1At] at hu'
          rcases List.mem_singleton.mp hu' with rfl
          exact worldListClean_cons h (atomClean_slotListClean (h.1 x S hl _ ha))
            (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact True.intro)

/-- testTypeP's outputs carry no bare list atoms (classes and
    singletons only). -/
theorem testTypeP_list_clean (p : Prim) : SlotListClean ((testTypeP p).getD []) := by
  intro a ha
  cases p with
  | pIsObj =>
      simp only [testTypeP, Option.getD, objT] at ha
      rcases List.mem_cons.mp ha with rfl | htl
      · exact True.intro
      · rcases List.mem_singleton.mp htl with rfl
        exact True.intro
  | pIsNotObj | pIsNotU =>
      all_goals simp only [testTypeP, Option.getD, anyOf] at ha
      all_goals rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
      all_goals exact True.intro
  | pIsU | pIsNull | pIsTrue | pIsFalse | pIsStr _ =>
      all_goals simp only [testTypeP, Option.getD] at ha
      all_goals rcases List.mem_singleton.mp ha with rfl
      all_goals exact True.intro
  | pNullOrUnd =>
      simp only [testTypeP, Option.getD] at ha
      rcases List.mem_cons.mp ha with rfl | htl
      · exact True.intro
      · rcases List.mem_singleton.mp htl with rfl
        exact True.intro
  | pIsType s =>
      simp only [testTypeP, Option.getD] at ha
      unfold typeMask at ha
      split at ha
      all_goals first
        | (rcases List.mem_singleton.mp ha with rfl; exact True.intro)
        | exact absurd ha (by simp)
  | _ => simp only [testTypeP, Option.getD] at ha; exact absurd ha (by simp)

theorem testTypeP_some_clean (p : Prim) (ps : Ty) (h : testTypeP p = some ps) :
    SlotListClean ps := by
  have hps := testTypeP_list_clean p
  rw [h] at hps
  exact hps

theorem anyT_list_clean : SlotListClean anyT := by
  intro a ha
  rw [anyT, anyOf] at ha
  rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
  exact True.intro

/-- genericJoinEnv's bindings are anyT (clean) appended to Γ. -/
theorem genericJoinEnv_list_clean {η : HeapCallableTy} {Γ : TyEnv}
    {ws : Worlds} {xs : List «String»} (hΓ : EnvListClean Γ) :
    EnvListClean (genericJoinEnv η Γ ws xs) := by
  intro x t hlk
  rw [genericJoinEnv, tyLookup_append] at hlk
  cases hJ : tyLookup (xs.map fun x' => (x', genericJoinBinding η Γ ws xs x')) x with
  | none => rw [hJ] at hlk; exact hΓ x t hlk
  | some bind =>
      rw [hJ] at hlk
      have hval : bind = anyT := by
        have hpair : (x, bind) ∈ xs.map fun x' => (x', genericJoinBinding η Γ ws xs x') :=
          tyLookup_some_mem _ x bind hJ
        simp only [List.mem_map] at hpair
        obtain ⟨x', hx', hbx⟩ := hpair
        injection hbx with hnxeq hbeq
        have : genericJoinBinding η Γ ws xs x = anyT := rfl
        exact this ▸ hbeq.symm ▸ rfl
      rw [hval] at hlk
      injection hlk with htl
      intro a ha
      rw [← htl] at ha
      exact anyT_list_clean a ha

/-- The σ-replaced world stays clean. -/
theorem worldListClean_σ_replace {w : World} {σ' : List Ty}
    (hclean : WorldListClean w) (hσ' : ∀ s ∈ σ', SlotListClean s) :
    WorldListClean { w with σ := σ' } :=
  ⟨hclean.1, fun s hs => hσ' s hs⟩

/-- The Γ+σ-replaced world stays clean (kSet). -/
theorem worldListClean_bind_σ {w : World} {x : «String»} {t : Ty} {σ' : List Ty}
    (hclean : WorldListClean w) (ht : SlotListClean t)
    (hσ' : ∀ s ∈ σ', SlotListClean s) :
    WorldListClean { w with Γ := (x, t) :: w.Γ, σ := σ' } :=
  ⟨envListClean_cons hclean.1 ht, fun s hs => hσ' s hs⟩

/-- The completion judgement's slot is clean: the complN wraps
    remember the payload's cleanliness (the PendingsListClean). -/
theorem complTy_list_clean {cs : List Pending} (h : PendingsListClean cs) :
    SlotListClean (complTy cs) := by
  intro a ha
  unfold complTy at ha
  rcases List.mem_append.mp ha with h1 | h2
  · simp only [List.mem_flatten] at h1
    obtain ⟨l, hl, hal⟩ := h1
    simp only [List.mem_filterMap] at hl
    obtain ⟨pend, hpend, hpl⟩ := hl
    have hpendC := h pend hpend
    cases pend with
    | normal t =>
        injection hpl with hpl2
        rw [← hpl2] at hal
        rcases List.mem_map.mp hal with ⟨b, hb, hab⟩
        rw [← hab]
        exact hpendC b hb
    | throw => exact absurd hpl (by simp)
  · split at h2
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact True.intro
      · cases h2'
    · cases h2

theorem sigFind_list_clean {sigs : SigTable} {f : «String»}
    {pr : List Ty × List Pending}
    (hsf : sigFind sigs f = some pr) (hsig : SigTableListClean sigs) :
    PendingsListClean pr.2 := by
  obtain ⟨p, hp, hpe⟩ := sigFind_mem sigs f pr hsf
  have h := hsig p hp
  rw [show p.2 = pr from hpe] at h
  exact h

/-- mopResult's payloads are classes and descriptors — never bare
    list atoms. -/
theorem mopResult_pendings_list_clean (nm : «String») :
    PendingsListClean (mopResult nm) := by
  intro pend hpend
  cases pend with
  | throw => exact True.intro
  | normal t =>
      intro a ha
      unfold mopResult at hpend
      split at hpend
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · rcases List.mem_cons.mp he with he2 | he2
          · exact absurd he2 (by simp)
          · exact absurd he2 (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · rcases List.mem_cons.mp he with he2 | he2
          · exact absurd he2 (by simp)
          · exact absurd he2 (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [objT, List.mem_cons, List.mem_singleton] at ha
          rcases ha with rfl | rfl | ha2
          · exact True.intro
          · exact True.intro
          · exact absurd ha2 (by simp)
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_append.mp ha with h | h
          · rcases List.mem_singleton.mp h with rfl
            exact True.intro
          · simp only [objT, List.mem_cons, List.mem_singleton] at h
            rcases h with rfl | rfl | h2
            · exact True.intro
            · exact True.intro
            · exact absurd h2 (by simp)
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [langT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_singleton.mp ha with rfl
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_singleton.mp ha with rfl
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_singleton.mp ha with rfl
          exact True.intro
        · exact absurd he (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact True.intro
          · exact absurd ha' (by simp)
        · rcases List.mem_cons.mp he with he2 | he2
          · injection he2 with hte
            subst hte
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact True.intro
            · exact absurd ha' (by simp)
          · rcases List.mem_cons.mp he2 with he3 | he3
            · injection he3 with hte
              subst hte
              rcases List.mem_singleton.mp ha with rfl
              exact True.intro
            · exact absurd he3 (by simp)
      ·
        rcases List.mem_cons.mp hpend with he | he
        · injection he with hte
          subst hte
          simp only [anyT, anyOf, List.mem_map] at ha
          obtain ⟨c, -, rfl⟩ := ha
          exact True.intro
        · rcases List.mem_cons.mp he with he2 | he2
          · exact absurd he2 (by simp)
          · exact absurd he2 (by simp)

/-- primTys's output slots are clean (anyT and the boolean
    class). -/
theorem primTys_tout_list_clean : ∀ (p : Prim) (tin tout : Ty),
    primTys p = some (tin, tout) → SlotListClean tout := by
  intro p tin tout h
  intro a ha
  cases p with
  | pThrowC | pWrapC | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion
  | pPred _ _ =>
      exact absurd h (by simp [primTys])
  | pIsObj | pIsNotObj | pIsNotU | pIsU | pHasCall | pHasCtor | pNullOrUnd
  | pIsNull | pIsTrue | pIsFalse | pIsType _ | pHasField _ | pIsStr _ =>
      injection h with hp
      injection hp with _ h2
      rw [← h2] at ha
      rcases List.mem_singleton.mp ha with rfl
      exact True.intro
  | pDescField _ =>
      injection h with hp
      injection hp with _ h2
      rw [← h2] at ha
      exact anyT_list_clean a ha

set_option maxHeartbeats 4000000 in
/-- step1's worlds stay list-clean: the pushes are the primTys
    classes, the complN-wrapped payloads (remembering the sigs'
    cleanliness), the boolean verdicts, the complNormals (the t's
    own atoms), the unwrap's inners (the wrap remembered them), the
    class pushes. -/
theorem step1_list_clean (sigs : SigTable) (i : Instr) (w : World)
    (hsig : SigTableListClean sigs) (hclean : WorldListClean w) :
    ∀ u ∈ (step1 sigs i w).getD [], WorldListClean u := by
  intro u hu
  cases i with
  | kPrim1 p =>
      have hkey : ∀ (tin tout : Ty), primTys p = some (tin, tout) →
          SlotListClean tout :=
        fun tin tout hpt => primTys_tout_list_clean p tin tout hpt
      cases hp : primTys p with
      | none =>
          cases p with
          | pWrapC =>
              simp only [step1] at hu
              cases hσ : w.σ with
              | nil => rw [hσ] at hu; exact absurd hu (by simp)
              | cons t σ' =>
                  rw [hσ] at hu
                  simp only at hu
                  split at hu
                  · rcases List.mem_singleton.mp hu with rfl
                    exact worldListClean_σ_replace hclean
                      (fun s' hs' => hclean.2 s' (by rw [hσ]; exact hs'))
                  · cases hb : bareSlot t with
                    | none => rw [hb] at hu; exact absurd hu (by simp)
                    | some wt =>
                        rw [hb] at hu
                        rcases List.mem_singleton.mp hu with rfl
                        exact worldListClean_σ_replace hclean
                          (fun s' hs' => by
                            intro a ha
                            rcases List.mem_cons.mp hs' with h | h
                            · rw [h] at ha
                              simp only [List.mem_map] at ha
                              obtain ⟨b, hb2, hab⟩ := ha
                              rw [← hab]
                              exact hclean.2 t (by rw [hσ]; exact List.mem_cons_self ..) b
                                (bareSlot_mem t wt hb b hb2)
                            · exact hclean.2 s'
                                (by rw [hσ]; exact List.mem_cons_of_mem _ h) a ha)
          | pThrowC =>
              simp only [step1] at hu
              cases hσ : w.σ with
              | nil => rw [hσ] at hu; exact absurd hu (by simp)
              | cons t σ' =>
                  rw [hσ] at hu
                  simp only at hu
                  rcases List.mem_singleton.mp hu with rfl
                  exact worldListClean_σ_replace hclean
                    (fun s' hs' => by
                      intro a ha
                      rcases List.mem_cons.mp hs' with h | h
                      · rw [h] at ha
                        rcases List.mem_singleton.mp ha with rfl
                        exact True.intro
                      · exact hclean.2 s'
                          (by rw [hσ]; exact List.mem_cons_of_mem _ h) a ha)
          | pIsObj | pIsNotObj | pIsNotU | pIsU | pHasCall | pHasCtor | pNullOrUnd
          | pIsNull | pIsTrue | pIsFalse | pIsType _ | pHasField _ | pIsStr _
          | pDescField _ | pPred _ _ | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion =>
              simp only [step1, hp] at hu
              rcases List.mem_singleton.mp hu with rfl
              exact hclean
      | some tt =>
          obtain ⟨tin, tout⟩ := tt
          cases p with
          | pWrapC => exact absurd hp (by simp [primTys])
          | pThrowC => exact absurd hp (by simp [primTys])
          | pIsObj | pIsNotObj | pIsNotU | pIsU | pHasCall | pHasCtor | pNullOrUnd
          | pIsNull | pIsTrue | pIsFalse | pIsType _ | pHasField _ | pIsStr _
          | pDescField _ | pPred _ _ | pUnwrapC | pIsNormalC | pIsThrowC | pIsCompletion =>
              simp only [step1, hp] at hu
              cases hσ : w.σ with
              | nil => rw [hσ] at hu; exact absurd hu (by intro hc; cases hc)
              | cons ts σ' =>
                  rw [hσ] at hu
                  simp only [popTy] at hu
                  by_cases htm : tmoves ts tin = true
                  · rw [if_pos htm] at hu
                    rcases List.mem_singleton.mp hu with rfl
                    exact worldListClean_σ_replace hclean
                      (fun s' hs' => by
                        intro a ha
                        rcases List.mem_cons.mp hs' with h | h
                        · rw [h] at ha
                          exact hkey tin tout hp a ha
                        · exact hclean.2 s'
                            (by rw [hσ]; exact List.mem_cons_of_mem _ h) a ha)
                  · rw [if_neg htm] at hu
                    exact absurd hu (by intro hc; cases hc)
  | kCall f n =>
      simp only [step1] at hu
      cases hsf : sigFind sigs f with
      | none => rw [hsf] at hu; exact absurd hu (by simp)
      | some pr =>
          obtain ⟨ps, retj⟩ := pr
          rw [hsf] at hu
          simp only at hu
          cases hlen : (ps.length == n) || (ps.length == n + 1) with
          | false => rw [hlen] at hu; exact absurd hu (by intro hc; cases hc)
          | true =>
              rw [hlen] at hu
              cases hpa : popArgs (if ps.length == n then ps else ps.take n) w.σ with
              | false => rw [hpa] at hu; exact absurd hu (by intro hc; cases hc)
              | true =>
                  rw [hpa] at hu
                  rcases List.mem_singleton.mp hu with rfl
                  exact worldListClean_σ_replace hclean
                    (fun s' hs' => by
                      intro a ha
                      rcases List.mem_cons.mp hs' with h | h
                      · rw [h] at ha
                        exact complTy_list_clean (sigFind_list_clean hsf hsig) a ha
                      · exact hclean.2 s' (List.mem_of_mem_drop h) a ha)
  | kSet x =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by simp)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          rcases List.mem_singleton.mp hu with rfl
          exact worldListClean_bind_σ hclean
            (hclean.2 t (by rw [hσ]; exact List.mem_cons_self ..))
            (fun s' hs' => hclean.2 s' (by rw [hσ]; exact List.mem_cons_of_mem _ hs'))
  | kPop =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by simp)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          rcases List.mem_singleton.mp hu with rfl
          exact worldListClean_σ_replace hclean
            (fun s' hs' => hclean.2 s' (by rw [hσ]; exact List.mem_cons_of_mem _ hs'))
  | kTest =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by intro hc; cases hc)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          by_cases hco : complOnly t = true
          · rw [if_pos hco] at hu
            cases hcn : complNormals t with
            | nil =>
                cases hcht : complHasThrow t with
                | false =>
                    simp only [hcn, hcht, List.nil_append] at hu
                    exact absurd hu (by intro hc; cases hc)
                | true =>
                    simp only [hcn, hcht, List.nil_append] at hu
                    rcases List.mem_singleton.mp hu with rfl
                    exact worldListClean_σ_replace hclean
                      (fun s' hs' => by
                        intro a ha
                        rcases List.mem_cons.mp hs' with h2 | h2
                        · rw [h2] at ha
                          rcases List.mem_singleton.mp ha with rfl
                          exact True.intro
                        · rcases List.mem_cons.mp h2 with h3 | h3
                          · rw [h3] at ha
                            rcases List.mem_singleton.mp ha with rfl
                            exact True.intro
                          · exact hclean.2 s'
                              (by rw [hσ]; exact List.mem_cons_of_mem _ h3) a ha)
            | cons n0 ns =>
                simp only [hcn, List.cons_append, List.nil_append] at hu
                rcases List.mem_cons.mp hu with rfl | h'
                · exact worldListClean_σ_replace hclean
                    (fun s' hs' => by
                      intro a ha
                      rcases List.mem_cons.mp hs' with h2 | h2
                      · rw [h2] at ha
                        rcases List.mem_singleton.mp ha with rfl
                        exact True.intro
                      · rcases List.mem_cons.mp h2 with h3 | h3
                        · rw [h3] at ha
                          exact hclean.2 t (by rw [hσ]; exact List.mem_cons_self ..) a
                            (complNormals_mem t a (by rw [hcn]; exact ha))
                        · exact hclean.2 s'
                            (by rw [hσ]; exact List.mem_cons_of_mem _ h3) a ha)
                · cases hcht : complHasThrow t with
                  | false => simp only [hcht] at h'; exact absurd h' (by simp)
                  | true =>
                      simp only [hcht] at h'
                      rcases List.mem_singleton.mp h' with rfl
                      exact worldListClean_σ_replace hclean
                        (fun s' hs' => by
                          intro a ha
                          rcases List.mem_cons.mp hs' with h2 | h2
                          · rw [h2] at ha
                            rcases List.mem_singleton.mp ha with rfl
                            exact True.intro
                          · rcases List.mem_cons.mp h2 with h3 | h3
                            · rw [h3] at ha
                              rcases List.mem_singleton.mp ha with rfl
                              exact True.intro
                            · exact hclean.2 s'
                                (by rw [hσ]; exact List.mem_cons_of_mem _ h3) a ha)
          · rw [if_neg hco] at hu
            exact absurd hu (by intro hc; cases hc)
  | kUnwrap =>
      simp only [step1] at hu
      cases hσ : w.σ with
      | nil => rw [hσ] at hu; exact absurd hu (by simp)
      | cons t σ' =>
          rw [hσ] at hu
          simp only at hu
          cases huw : unwrapSlot t with
          | none => rw [huw] at hu; exact absurd hu (by simp)
          | some ps =>
              rw [huw] at hu
              rcases List.mem_singleton.mp hu with rfl
              exact worldListClean_σ_replace hclean
                (fun s' hs' => by
                  intro a ha
                  rcases List.mem_cons.mp hs' with h2 | h2
                  · rw [h2] at ha
                    exact hclean.2 t (by rw [hσ]; exact List.mem_cons_self ..)
                      (VTy.complN a) (unwrapSlot_mem t ps huw a ha)
                  · exact hclean.2 s'
                      (by rw [hσ]; exact List.mem_cons_of_mem _ h2) a ha)
  | kIMeth nm n =>
      simp only [step1] at hu
      cases hlen : mopArity nm == some n with
      | false => rw [hlen] at hu; exact absurd hu (by intro hc; cases hc)
      | true =>
          rw [hlen] at hu
          cases hpn : popTyN n anyT w.σ with
        | none => rw [hpn] at hu; exact absurd hu (by intro hc; cases hc)
        | some σ1 =>
            rw [hpn] at hu
            simp only at hu
            cases hpa : popAObj σ1 with
            | none => rw [hpa] at hu; exact absurd hu (by intro hc; cases hc)
            | some σ2 =>
                rw [hpa] at hu
                simp only at hu
                rcases List.mem_singleton.mp hu with rfl
                exact worldListClean_σ_replace hclean
                  (fun s' hs' => by
                    intro a ha
                    rcases List.mem_cons.mp hs' with h2 | h2
                    · rw [h2] at ha
                      exact complTy_list_clean (mopResult_pendings_list_clean nm) a ha
                    · exact hclean.2 s' (popTyN_mem n anyT w.σ σ1 hpn s'
                        (popAObj_mem _ _ hpa s' h2)) a ha)
  | kMkList n =>
      simp only [step1] at hu
      cases hpn : popTyN n anyT w.σ with
      | none => rw [hpn] at hu; exact absurd hu (by simp)
      | some σ1 =>
          rw [hpn] at hu
          rcases List.mem_singleton.mp hu with rfl
          exact worldListClean_σ_replace hclean
            (fun s' hs' => by
              intro a ha
              rcases List.mem_cons.mp hs' with h2 | h2
              · rw [h2] at ha
                rcases List.mem_singleton.mp ha with rfl
                exact True.intro
              · exact hclean.2 s' (popTyN_mem n anyT w.σ σ1 hpn s' h2) a ha)
  | kNewSlot sn =>
      simp only [step1] at hu
      cases hsn : slotOfName sn with
      | none => rw [hsn] at hu; exact absurd hu (by simp)
      | some ord =>
          rw [hsn] at hu
          cases hpt : popTy anyT w.σ with
          | none => rw [hpt] at hu; exact absurd hu (by simp)
          | some σ1 =>
              rw [hpt] at hu
              rcases List.mem_singleton.mp hu with rfl
              exact worldListClean_σ_replace hclean
                (fun s' hs' => by
                  intro a ha
                  rcases List.mem_cons.mp hs' with h2 | h2
                  · rw [h2] at ha
                    simp only [objT, List.mem_cons, List.mem_singleton] at ha
                    rcases ha with rfl | rfl | h4
                    · exact True.intro
                    · exact True.intro
                    · exact absurd h4 (by simp)
                  · exact hclean.2 s' (popTy_mem _ _ _ hpt s' h2) a ha)
  | kRet | kIte _ _ | kAssert | kEval _ | kTestVar _ _ | kRepeatWhile _ _
  | kRepeatTest _ _ | kForStart _ _ | kForBody _ _ _ =>
      simp only [step1] at hu
      rcases List.mem_singleton.mp hu with rfl
      exact hclean

/-- boolBranchTC preserves the falls' list-cleanliness. -/
theorem boolBranchTC_list_clean (site : Instr)
    (ts : Ty) (tRes fRes : TCResult)
    (ht : ∀ v ∈ fallsOf tRes, WorldListClean v)
    (hf : ∀ v ∈ fallsOf fRes, WorldListClean v) :
    ∀ v ∈ fallsOf (boolBranchTC site ts tRes fRes), WorldListClean v := by
  unfold boolBranchTC
  refine foldl_mergeTC_list_clean ts
    (fun a =>
      match a with
      | .isValue (.boolean Bool.true) => tRes
      | .isValue (.boolean Bool.false) => fRes
      | .anyValue .bool => mergeTC tRes fRes
      | _ => .reject site "loop verdict is not boolean") vacOk ?_ ?_
  · intro v hv; exact absurd hv (by simp [fallsOf, vacOk])
  · intro a ha
    cases a with
    | isValue bv =>
        cases bv with
        | boolean b =>
            cases b with
            | true => exact ht
            | false => exact hf
        | undefined | null | listV _ | number _ | str _ | obj _
        | descV _ | compl _ _ => intro v hv; exact absurd hv (by simp [fallsOf])
    | anyValue c =>
        cases c with
        | bool => intro v hv; exact mergeTC_list_clean _ _ ht hf v hv
        | _ => intro v hv; exact absurd hv (by simp [fallsOf])
    | complN _ | complT | desc _ | notPresent =>
        intro v hv; exact absurd hv (by simp [fallsOf])

/-- checkRepeatWhileCore preserves the falls' list-cleanliness. -/
theorem checkRepeatWhileCore_list_clean
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (entryTy : Option Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (htail : ∀ v ∈ fallsOf (tailInvariant ()), WorldListClean v) :
    ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldListClean v := by
  intro u hu
  unfold checkRepeatWhileCore at hu
  cases hσ : w.σ with
  | cons t σ' => rw [hσ] at hu; exact absurd hu (by simp [fallsOf])
  | nil =>
    rw [hσ] at hu
    dsimp only at hu
    cases het : entryTy with
    | none => rw [het] at hu; exact absurd hu (by simp [fallsOf])
    | some t =>
      rw [het] at hu
      dsimp only at hu
      by_cases htm : tmoves t [VTy.anyValue Ctor.bool] = true
      · rw [if_pos htm] at hu
        cases hbe : bodyEntry with
        | reject s why => rw [hbe] at hu; exact absurd hu (by simp [fallsOf])
        | flows fb =>
          rw [hbe] at hu
          dsimp only at hu
          by_cases hneu : worldsStacksEmpty fb.falls = true
          · rw [if_pos hneu] at hu
            cases hty : typeOfE sigs
                (genericJoinEnv w.η w.Γ fb.falls (instrsWrites body)) c with
            | none => rw [hty] at hu; exact absurd hu (by simp [fallsOf])
            | some tj =>
              rw [hty] at hu
              dsimp only at hu
              by_cases htm2 : tmoves tj [VTy.anyValue Ctor.bool] = true
              · rw [if_pos htm2] at hu
                cases hbi : bodyInvariant with
                | reject s why => rw [hbi] at hu; exact absurd hu (by simp [fallsOf])
                | flows fj =>
                  rw [hbi] at hu
                  dsimp only at hu
                  split at hu
                  · split at hu
                    · exact absurd hu (by simp [fallsOf])
                    · rename_i _hstab _rbody fb heq
                      by_cases hbot : boolOnlyTrue tj = true
                      · rw [if_pos hbot] at heq hu
                        exact absurd hu (by simp [fallsOf])
                      · rw [if_neg hbot] at heq hu
                        have hmem : u ∈ fallsOf (tailInvariant ()) := by
                          rw [heq]
                          exact hu
                        exact htail u hmem
                  · exact absurd hu (by simp [fallsOf])
              · rw [if_neg htm2] at hu
                exact absurd hu (by simp [fallsOf])
          · rw [if_neg hneu] at hu
            exact absurd hu (by simp [fallsOf])
      · rw [if_neg htm] at hu
        exact absurd hu (by simp [fallsOf])

/-- checkRepeatWhileAux preserves the falls' list-cleanliness. -/
theorem checkRepeatWhileAux_list_clean
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr)
    (entryTy : Option Ty) (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (hcoreS : ∀ t : Ty, ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest
      (some (normalizeTy w.η t)) bodyEntry bodyInvariant tailEntry tailInvariant),
      WorldListClean v)
    (htail : ∀ v ∈ fallsOf (tailEntry ()), WorldListClean v) :
    ∀ v ∈ fallsOf (checkRepeatWhileAux sigs r w c body rest entryTy
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldListClean v := by
  intro u hu
  unfold checkRepeatWhileAux at hu
  split at hu
  · split at hu
    · exact absurd hu (by simp [fallsOf])
    · dsimp only at hu
      split at hu
      · exact boolBranchTC_list_clean (.kRepeatTest c body)
          _ _ (tailEntry ()) (fun u hu => hcoreS _ u hu) htail u hu
      · exact absurd hu (by simp [fallsOf])
  · exact absurd hu (by simp [fallsOf])

/-- checkRepeatTestAux preserves the falls' list-cleanliness. -/
theorem checkRepeatTestAux_list_clean
    (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (ts : Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult)
    (hcoreN : ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest none
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldListClean v)
    (hcoreS : ∀ t : Ty, ∀ v ∈ fallsOf (checkRepeatWhileCore sigs r w c body rest
      (some (normalizeTy w.η t)) bodyEntry bodyInvariant tailEntry tailInvariant),
      WorldListClean v)
    (htail : ∀ v ∈ fallsOf (tailEntry ()), WorldListClean v) :
    ∀ v ∈ fallsOf (checkRepeatTestAux sigs r w c body rest ts
      bodyEntry bodyInvariant tailEntry tailInvariant), WorldListClean v := by
  intro u hu
  refine boolBranchTC_list_clean (.kRepeatTest c body) ts
    (match typeOfE sigs w.Γ c with
     | none =>
         checkRepeatWhileCore sigs r w c body rest none
           bodyEntry bodyInvariant tailEntry tailInvariant
     | some t =>
         checkRepeatWhileCore sigs r w c body rest
           (some (normalizeTy w.η t)) bodyEntry bodyInvariant
           tailEntry tailInvariant)
    (tailEntry ()) ?_ htail u hu
  cases hty : typeOfE sigs w.Γ c with
  | none => exact hcoreN
  | some t => exact hcoreS t

/-- The payloadOf extraction: the outputs are the complN inners. -/
theorem payloadOf_mem : ∀ (t : Ty) (ps : Ty), payloadOf t = some ps →
    ∀ a ∈ ps, VTy.complN a ∈ t := by
  intro t
  induction t with
  | nil => intro ps hps; exact absurd hps (by simp [payloadOf])
  | cons b rest ih =>
      intro ps hps a ha
      cases b with
      | complN p =>
          cases rest with
          | nil =>
              rw [show payloadOf [VTy.complN p] = some [p] from rfl] at hps
              injection hps with hps2
              rw [← hps2] at ha
              rcases List.mem_cons.mp ha with rfl | htl
              · exact List.mem_cons_self ..
              · exact absurd htl (by simp)
          | cons r2 rs =>
              have heq : payloadOf (VTy.complN p :: r2 :: rs) =
                  (match payloadOf (r2 :: rs) with
                   | some psq => some (p :: psq) | none => none) := rfl
              rw [heq] at hps
              cases hpr : payloadOf (r2 :: rs) with
              | none => rw [hpr] at hps; exact absurd hps (by simp)
              | some ps2 =>
                  rw [hpr] at hps
                  injection hps with hps2
                  rw [← hps2] at ha
                  rcases List.mem_cons.mp ha with rfl | htl
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih ps2 hpr a htl)
      | isValue v | anyValue c | desc fs | complT | notPresent =>
          simp only [payloadOf] at hps
          exact absurd hps (by simp)

theorem payloadOf_list_clean {t : Ty} {ps : Ty}
    (h : SlotListClean t) (hps : payloadOf t = some ps) :
    SlotListClean ps :=
  fun a ha => h (VTy.complN a) (payloadOf_mem t ps hps a ha)

/-- The payloadsOf extraction: the outputs are the complN inners. -/
theorem payloadsOf_mem {t : Ty} {a : VTy} (h : a ∈ payloadsOf t) :
    VTy.complN a ∈ t := by
  simp only [payloadsOf, List.mem_flatMap] at h
  rcases h with ⟨b, hb, hba⟩
  cases b with
  | complN p =>
      rcases List.mem_singleton.mp hba with rfl
      exact hb
  | isValue v | anyValue c | desc fs | complT | notPresent =>
      exact absurd hba (by simp)

/-- The bareOf extraction: the outputs are the input's atoms. -/
theorem bareOf_mem : ∀ (t : Ty) (bt : Ty), bareOf t = some bt →
    ∀ a ∈ bt, a ∈ t := by
  intro t
  induction t with
  | nil =>
      intro ps hps a ha
      injection hps with hps2
      rw [← hps2] at ha
      exact absurd ha (by simp)
  | cons b rest ih =>
      intro ps hps a ha
      have heq : bareOf (b :: rest) =
          (match isBareVTy b with
           | Bool.true => (bareOf rest).map (fun psq => b :: psq)
           | Bool.false => none) := rfl
      rw [heq] at hps
      cases hb : isBareVTy b with
      | false => rw [hb] at hps; exact absurd hps (by simp)
      | true =>
          rw [hb] at hps
          cases hbr : bareOf rest with
          | none => rw [hbr] at hps; exact absurd hps (by simp)
          | some bt2 =>
              rw [hbr] at hps
              change some (b :: bt2) = some ps at hps
              injection hps with hps2
              rw [← hps2] at ha
              rcases List.mem_cons.mp ha with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih bt2 hbr a htl)

/-- The completion payload union is clean under the judgement's. -/
theorem complPayload_list_clean {cs : List Pending} (h : PendingsListClean cs) :
    SlotListClean (complPayload cs) := by
  intro a ha
  simp only [complPayload, List.mem_flatten] at ha
  rcases ha with ⟨l, hl, hal⟩
  simp only [List.mem_filterMap] at hl
  rcases hl with ⟨pend, hpend, hpl⟩
  cases pend with
  | normal t =>
      injection hpl with hpl2
      rw [← hpl2] at hal
      exact h (Pending.normal t) hpend a hal
  | throw => exact absurd hpl (by simp)

theorem typeOfE_list_clean (sigs : SigTable) (hsig : SigTableListClean sigs)
    (Γ : TyEnv) (hΓ : EnvListClean Γ)
    (hlit : ∀ (v : JSValue), AtomClean (typeOfV v)) :
    ∀ (e : Expr) (S : Ty), typeOfE sigs Γ e = some S → SlotListClean S := by
  intro e
  induction e using typeOfE.induct
  case sigs => exact sigs
  case Γ => exact Γ
  case motive1 => exact True
  case case1 => exact True.intro
  case case2 => exact True.intro
  case case3 => exact True.intro
  case case4 =>
    rename_i x
    intro S h
    rw [typeOfE] at h
    exact hΓ x S h
  case case5 =>
    rename_i n
    intro S h
    rw [typeOfE] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case6 =>
    rename_i vs hp
    intro S h
    rw [typeOfE, if_pos hp] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact List.all_eq_true.mp hp
  case case7 =>
    rename_i vs hp
    intro S h
    rw [typeOfE, if_neg hp] at h
    exact absurd h (by simp)
  case case8 =>
    rename_i v hx
    intro S h
    cases v with
    | listV vs => exact (hx vs rfl).elim
    | undefined | null | boolean _ | number _ | str _ | obj _
    | descV _ | compl _ _ =>
        simp only [typeOfE] at h
        injection h with h2
        rw [← h2]
        intro a ha
        rcases List.mem_singleton.mp ha with rfl
        exact hlit _
  case case9 =>
    rename_i name
    intro S h
    rw [typeOfE] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case10 =>
    rename_i e
    intro S h
    rw [typeOfE] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case11 =>
    rename_i e
    intro S h
    rw [typeOfE] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case12 =>
    rename_i e
    intro S h
    rw [typeOfE] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case13 =>
    rename_i e ps ht ih
    intro S h
    rw [typeOfE, ht] at h
    exact payloadOf_list_clean (ih ps ht) h
  case case14 =>
    rename_i e ht _
    intro S h
    rw [typeOfE, ht] at h
    exact absurd h (by simp)
  case case15 =>
    rename_i e ps ht ih
    intro S h
    rw [typeOfE, ht] at h
    dsimp only at h
    cases hb : bareOf ps with
    | none => rw [hb] at h; exact absurd h (by simp)
    | some bt =>
        rw [hb] at h
        change some (bt.map VTy.complN) = some S at h
        injection h with h2
        rw [← h2]
        intro a ha
        rcases List.mem_map.mp ha with ⟨p, hp2, hap⟩
        rw [← hap]
        exact ih ps ht p (bareOf_mem ps bt hb p hp2)
  case case16 =>
    rename_i e ht _
    intro S h
    rw [typeOfE, ht] at h
    exact absurd h (by simp)
  case case17 =>
    rename_i f as ps retj hsf ts hts hcond _
    intro S h
    rw [typeOfE, hsf, hts] at h
    dsimp only at h
    rw [if_pos hcond] at h
    injection h with h2
    rw [← h2]
    exact complPayload_list_clean (sigFind_list_clean hsf hsig)
  case case18 =>
    rename_i f as ps retj hsf ts hts hcond _
    intro S h
    rw [typeOfE, hsf, hts] at h
    dsimp only at h
    rw [if_neg hcond] at h
    exact absurd h (by simp)
  case case19 =>
    rename_i f as ps retj hsf hts _
    intro S h
    rw [typeOfE, hsf, hts] at h
    exact absurd h (by simp)
  case case20 =>
    rename_i f as hsf
    intro S h
    rw [typeOfE, hsf] at h
    exact absurd h (by simp)
  case case21 =>
    rename_i nm recv args k hma hcond ih _
    intro S h
    rw [typeOfE, hma] at h
    dsimp only at h
    rw [if_pos hcond] at h
    injection h with h2
    rw [← h2]
    exact complPayload_list_clean (mopResult_pendings_list_clean nm)
  case case22 =>
    rename_i nm recv args k hma hcond ih _
    intro S h
    rw [typeOfE, hma] at h
    dsimp only at h
    rw [if_neg hcond] at h
    exact absurd h (by simp)
  case case23 =>
    rename_i nm recv args hma
    intro S h
    rw [typeOfE, hma] at h
    exact absurd h (by simp)
  case case24 =>
    rename_i nm x hv ps1 ht ps hpo ih
    intro S h
    rw [typeOfE, if_pos hv, ht] at h
    simp only [hpo] at h
    injection h with h2
    rw [← h2]
    exact payloadOf_list_clean (ih ps1 ht) hpo
  case case25 =>
    rename_i nm x hv ps ht hpo ih
    intro S h
    rw [typeOfE, if_pos hv, ht] at h
    simp only [hpo] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_append.mp ha with h1 | h1
    · exact ih ps ht (VTy.complN a) (payloadsOf_mem h1)
    · exact complPayload_list_clean (mopResult_pendings_list_clean nm) a h1
  case case26 =>
    rename_i nm x hv ht _
    intro S h
    rw [typeOfE, if_pos hv, ht] at h
    exact absurd h (by simp)
  case case27 =>
    rename_i nm x hv hcond _
    intro S h
    rw [typeOfE, if_neg hv, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    exact complPayload_list_clean (mopResult_pendings_list_clean nm)
  case case28 =>
    rename_i nm x hv hcond _
    intro S h
    rw [typeOfE, if_neg hv, if_neg hcond] at h
    exact absurd h (by simp)
  case case29 =>
    rename_i es hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case30 =>
    rename_i es hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case31 =>
    rename_i x ps ht hcond _
    intro S h
    rw [typeOfE, ht] at h
    dsimp only at h
    rw [if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case32 =>
    rename_i x ps ht h1 h2 _
    intro S h
    rw [typeOfE, ht] at h
    dsimp only at h
    rw [if_neg h1, if_pos h2] at h
    injection h with h3
    rw [← h3]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case33 =>
    rename_i x ps ht h1 h2 _
    intro S h
    rw [typeOfE, ht] at h
    dsimp only at h
    rw [if_neg h1, if_neg h2] at h
    injection h with h3
    rw [← h3]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case34 =>
    rename_i x ht _
    intro S h
    rw [typeOfE, ht] at h
    exact absurd h (by simp)
  case case35 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case36 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case37 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case38 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case39 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case40 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case41 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case42 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case43 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case44 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case45 =>
    rename_i b x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case46 =>
    rename_i b x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case47 =>
    rename_i str x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case48 =>
    rename_i str x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case49 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case50 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case51 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case52 =>
    rename_i x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case53 =>
    rename_i ty x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case54 =>
    rename_i ty x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)
  case case55 =>
    rename_i name x hcond _
    intro S h
    rw [typeOfE, if_pos hcond] at h
    injection h with h2
    rw [← h2]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact True.intro
  case case56 =>
    rename_i name x hcond _
    intro S h
    rw [typeOfE, if_neg hcond] at h
    exact absurd h (by simp)

set_option maxHeartbeats 4000000 in
/-- THE LIST-CLEANLINESS PRESERVATION: checkSeq's fall worlds stay
    list-clean (the pushes are the typeOfE-results — the
    const-list policy row guarantees the elements; the kMkList
    pushes the class; the kUnwrap's payloads are covered by the
    sig table's own cleanliness; the kSets bind clean σ-slots). -/
theorem checkSeq_list_clean (sigs : SigTable) (r : Ty) (w : World)
    (seq : List Instr) (hsig : SigTableListClean sigs)
    (hlit : ∀ (v : JSValue), AtomClean (typeOfV v)) :
    WorldListClean w →
    ∀ u ∈ fallsOf (checkSeq sigs r w seq), WorldListClean u := by
  induction sigs, r, w, seq using checkSeq.induct
  case motive2 => rename_i sigs r w writes body rest site; exact
    (SigTableListClean sigs → WorldListClean w →
      ∀ u ∈ fallsOf (checkLoopFixed sigs r w writes body rest site),
        WorldListClean u : Prop)
  case motive3 => rename_i η sigs r body writes σ Γ; exact (True : Prop)
  case motive4 => rename_i sigs r w x body rest elems; exact
    (SigTableListClean sigs → WorldListClean w →
      ∀ u ∈ fallsOf (checkForList sigs r w x body rest elems),
        WorldListClean u : Prop)
  case case1 =>
    intro hclean u hu
    simp only [checkSeq, fallsOf] at hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hclean
    · exact absurd hmem (by simp)
  case case2 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro hclean u hu
    simp only [checkSeq, hσ, htm, fallsOf] at hu
    exact absurd hu (by simp)
  case case3 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro hclean u hu
    simp only [checkSeq, hσ, htm, fallsOf] at hu
    exact absurd hu (by simp)
  case case9 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case10 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case11 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case12 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case13 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case14 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case15 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case16 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case17 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case18 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case19 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case20 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case21 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case22 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case23 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case24 =>
    rename_i ih
    intro hclean u hu
    rw [checkSeq] at hu
    exact ih hsig hclean u hu
  case case4 =>
    rename_i sigs r w tail hσ
    intro hclean u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    exact absurd hu (by simp)
  case case5 =>
    rename_i sigs r w t e rest hσ
    intro hclean u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    exact absurd hu (by simp)
  case case25 =>
    rename_i hguard ih
    intro hclean u hu
    rw [checkSeq, if_pos hguard] at hu
    exact ih hsig hclean u hu
  case case26 =>
    rename_i hnot hnone
    intro hclean u hu
    rw [checkSeq, if_neg hnot, hnone] at hu
    exact absurd hu (by simp [fallsOf])
  case case29 =>
    rename_i hnone
    intro hclean u hu
    rw [checkSeq, hnone] at hu
    · exact absurd hu (by simp [fallsOf])
    all_goals assumption
  case case43 =>
    rename_i sigs r w c body rest hpop
    intro hclean u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case44 =>
    rename_i sigs r w c body rest hpop hnil
    intro hclean u hu
    rw [checkSeq, hpop, hnil] at hu
    exact absurd hu (by simp [fallsOf])
  case case46 =>
    rename_i sigs r w c body rest hpop
    intro hclean u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case47 =>
    rename_i sigs r w x body rest hpop
    intro hclean u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case49 =>
    rename_i hpop hnil
    intro hclean u hu
    rw [checkSeq, hpop, hnil] at hu
    exact absurd hu (by simp [fallsOf])
  case case50 =>
    rename_i sigs r w x body rest hpop
    intro hclean u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case52 =>
    rename_i sigs r w rest hσ
    intro hclean u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    exact absurd hu (by simp)
  case case54 =>
    rename_i sigs r w i rest hstep
    intro hclean u hu
    simp only [checkSeq, hstep, fallsOf] at hu
    exact absurd hu (by simp)
  case case51 =>
    rename_i sigs r w x elems body rest ih
    intro hclean u hu
    simp only [checkSeq, fallsOf] at hu
    exact ih hsig hclean u hu
  case case56 =>
    rename_i sigs r w writes body rest site Γstar site' why hbody ih2 ih1
    intro hsig hclean u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.reject site' why := hbody
    simp only [checkLoopFixed, hb, fallsOf] at hu
    exact absurd hu (by simp)
  case case57 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks fr hrest
      ih3 ih2 ih1
    intro hsig hclean u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    have hr : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs r
            body writes w.σ) (bigBound body) w.Γ) fb.falls writes,
          σ := w.σ } rest
        = TCResult.flows fr := hrest
    have hcleanJ : WorldListClean
        { w with Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs r
            body writes w.σ) (bigBound body) w.Γ) fb.falls writes } :=
      ⟨loopJoinEnv_list_clean (η := w.η)
        (iterRound_envClean (η := w.η) (sigs := sigs) (r := r)
          (body := body) (writes := writes) (σ := w.σ) w.Γ
          (bigBound body) hclean.1), hclean.2⟩
    simp only [checkLoopFixed, hb, hstacks, hr, fallsOf] at hu
    exact ih1 hsig hcleanJ u (by rw [hr]; exact hu)
  case case58 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks hrest
      ih3 ih2 ih1
    intro hsig hclean u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, hstacks] at hu
    cases hres : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η Γstar fb.falls writes, σ := w.σ } rest with
    | flows fr => exact absurd hres (hrest fr)
    | reject s why =>
        rw [hres] at hu
        exact absurd hu (by simp [fallsOf])
  case case59 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks ih2 ih1
    intro hsig hclean u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, if_neg hstacks, fallsOf] at hu
    exact absurd hu (by simp)
  case case60 =>
    rename_i η sigs r body writes σ Γ a hbody ih1
    exact True.intro
  case case61 =>
    rename_i η sigs r body writes σ Γ s why hbody ih1
    exact True.intro
  case case62 =>
    rename_i sigs r w x body rest ih
    intro hsig hclean u hu
    simp only [checkForList, fallsOf] at hu
    exact ih hsig hclean u hu
  case case63 =>
    rename_i sigs r w x body rest v0 vs' site why hblock ih
    intro hsig hclean u hu
    simp only [checkForList, hblock, fallsOf] at hu
    exact absurd hu (by simp)
  case case64 =>
    rename_i sigs r w x body rest v0 vs' fb hblock ih2 ih1
    intro hsig hclean u hu
    simp only [checkForList, hblock] at hu
    refine foldl_mergeTC_list_clean fb.falls
      (fun u => checkForList sigs r u x body rest vs') noFlows ?_ ?_ u hu
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, noFlows])
    · intro u2 hu2 v2 hv2
      have hueta : u2.η = w.η :=
        checkSeq_falls_eta sigs r w (.kEval (.const v0) :: .kSet x :: body) u2
          (by rw [hblock]; exact hu2)
      have hcleanU : WorldListClean u2 :=
        ih2 hsig hclean u2 (by rw [hblock]; exact hu2)
      exact ih1 u2 hsig hcleanU v2 hv2
  case case6 =>
    rename_i sigs r w t e rest ts σ' hσ ih2 ih1
    intro hclean u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    -- the verdict fold: the booleans take the branches (ih1/ih2);
    -- any-bool merges both; the other atoms reject vacuously.
    have hclean' : WorldListClean { w with σ := σ' } :=
      worldListClean_tail hclean hσ
    refine foldl_mergeTC_list_clean ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w with σ := σ' } (t ++ rest)
        | .isValue (.boolean Bool.false) =>
            checkSeq sigs r { w with σ := σ' } (e ++ rest)
        | .anyValue .bool =>
            mergeTC (checkSeq sigs r { w with σ := σ' } (t ++ rest))
              (checkSeq sigs r { w with σ := σ' } (e ++ rest))
        | _ => .reject (.kIte t e) "kIte: verdict is not boolean") vacOk ?_ ?_ u hu
    · intro v hv; exact absurd hv (by simp [fallsOf, vacOk])
    · intro a ha
      cases a with
      | isValue bv =>
          cases bv with
          | boolean b =>
              cases b with
              | true => exact ih2 hsig hclean'
              | false => exact ih1 hsig hclean'
          | undefined | null | listV _ | number _ | str _ | obj _
          | descV _ | compl _ _ =>
              intro v hv; exact absurd hv (by simp [fallsOf])
      | anyValue c =>
          cases c with
          | bool =>
              intro v hv
              exact mergeTC_list_clean _ _ (ih2 hsig hclean') (ih1 hsig hclean') v hv
          | _ => intro v hv; exact absurd hv (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent =>
          intro v hv; exact absurd hv (by simp [fallsOf])
  case case7 =>
    rename_i sigs r w x rest hnone ih
    intro hclean u hu
    simp only [checkSeq, hnone, fallsOf] at hu
    exact ih hsig (worldListClean_σ_cons hclean
      (by intro a ha; rcases List.mem_singleton.mp ha with rfl; exact True.intro)) u hu
  case case8 =>
    rename_i sigs r w x rest S hsome ih
    intro hclean u hu
    simp only [checkSeq, fallsOf, hsome] at hu
    exact fork_list_clean (Instr.kEval (Expr.varNotPresent x))
      (split1 x [VTy.notPresent] w) (fun u' => checkSeq sigs r u' rest)
      (fun u' hu' v hv =>
        ih u' hsig (split1_list_clean x [VTy.notPresent] w
          (by intro a ha; rcases List.mem_singleton.mp ha with rfl; exact True.intro)
          hclean u' hu') v hv) u hu
  case case31 =>
    rename_i sigs r w x rest f b dec hsome ih
    intro hclean u hu
    rw [checkSeq, hsome] at hu
    · exact fork_list_clean (Instr.kTestVar x (Prim.pPred f b))
        (splitP1Und x b dec w) (fun u' => checkSeq sigs r u' rest)
        (fun u' hu' v hv =>
          ih u' hsig (splitP1Und_list_clean x b dec w hclean u' hu') v hv) u hu
    all_goals assumption
  case case32 =>
    rename_i sigs r w x rest f b hdec hnone
    intro hclean u hu
    simp only [checkSeq, hdec, hnone, fallsOf] at hu
    exact absurd hu (by simp)
  case case33 =>
    rename_i sigs r w x rest f b hdec S hsome ih
    intro hclean u hu
    simp only [checkSeq, hdec, hsome, fallsOf] at hu
    exact ih hsig (worldListClean_σ_cons hclean
      (by intro a ha; rcases List.mem_singleton.mp ha with rfl; exact True.intro)) u hu
  case case34 =>
    rename_i sigs r w x rest dec hsome ih
    intro hclean u hu
    rw [checkSeq, hsome] at hu
    exact fork_list_clean (Instr.kTestVar x (Prim.pIsNormalC))
      (splitP1 x dec w) (fun u' => checkSeq sigs r u' rest)
      (fun u' hu' v hv =>
        ih u' hsig (splitP1_list_clean x dec w hclean u' hu') v hv) u hu
  case case35 =>
    rename_i x rest hdec hnone
    intro hclean u hu
    rw [checkSeq, hdec, hnone] at hu
    exact absurd hu (by simp [fallsOf])
  case case36 =>
    rename_i sigs r w x rest hdec hsome ih
    intro hclean u hu
    rw [checkSeq, hdec, hsome] at hu
    exact ih hsig (worldListClean_σ_cons hclean
      (by intro a ha; rcases List.mem_singleton.mp ha with rfl; exact True.intro)) u hu
  case case37 =>
    rename_i sigs r w x rest dec hsome ih
    intro hclean u hu
    rw [checkSeq, hsome] at hu
    exact fork_list_clean (Instr.kTestVar x (Prim.pIsThrowC))
      (splitP1 x dec w) (fun u' => checkSeq sigs r u' rest)
      (fun u' hu' v hv =>
        ih u' hsig (splitP1_list_clean x dec w hclean u' hu') v hv) u hu
  case case38 =>
    rename_i x rest hdec hnone
    intro hclean u hu
    rw [checkSeq, hdec, hnone] at hu
    exact absurd hu (by simp [fallsOf])
  case case39 =>
    rename_i sigs r w x rest S hlook hdec ih
    intro hclean u hu
    rw [checkSeq, hdec, hlook] at hu
    exact ih hsig (worldListClean_σ_cons hclean
      (by intro a ha; rcases List.mem_singleton.mp ha with rfl; exact True.intro)) u hu
  case case40 =>
    rename_i sigs r w x p rest ps htest hpred hnormal hthrow ih
    intro hclean u hu
    rw [checkSeq, htest] at hu
    · exact fork_list_clean (Instr.kTestVar x p)
        (split1 x ps w) (fun u' => checkSeq sigs r u' rest)
        (fun u' hu' v hv =>
          ih u' hsig (split1_list_clean x ps w
            (testTypeP_some_clean p ps htest) hclean u' hu') v hv) u hu
    all_goals assumption
  case case41 =>
    rename_i sigs r w x p rest htest hlook hpred hnormal hthrow
    intro hclean u hu
    rw [checkSeq, htest, hlook] at hu
    · exact absurd hu (by simp [fallsOf])
    all_goals assumption
  case case42 =>
    rename_i sigs r w x p rest htest S hlook hpred hnormal hthrow ih
    intro hclean u hu
    rw [checkSeq, htest, hlook] at hu
    · exact ih hsig (worldListClean_σ_cons hclean
        (fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact True.intro)) u hu
    all_goals assumption
  case case27 =>
    rename_i sigs r w b f x rest hnot S hsome ih
    intro hclean u hu
    rw [checkSeq, if_neg hnot, hsome] at hu
    have hS : S = [VTy.anyValue Ctor.bool] := by
      rw [typeOfE] at hsome
      split at hsome
      · exact (Option.some.inj hsome).symm
      · exact absurd hsome (by simp)
    subst hS
    exact markThrow_list_clean sigs (Expr.isBoolVal b (Expr.call f [Expr.nv x])) _
      (ih hsig (worldListClean_σ_cons hclean
        (by intro a ha
            rcases List.mem_singleton.mp (by exact ha : a ∈ [VTy.anyValue Ctor.bool]) with rfl
            exact True.intro))) u hu
  case case53 =>
    rename_i sigs r w rest ts σ' hσ ih1
    intro hclean u hu
    have hclean0 : WorldListClean { w with σ := σ' } := worldListClean_tail hclean hσ
    rw [checkSeq, hσ] at hu
    dsimp only at hu
    refine foldl_mergeTC_list_clean ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) => checkSeq sigs r { w with σ := σ' } rest
        | .isValue (.boolean Bool.false) | .anyValue .bool =>
            markDebt "assert obligation not discharged"
              (checkSeq sigs r { w with σ := σ' } rest)
        | _ => .reject .kAssert "assert: verdict is not boolean") vacOk ?_ ?_ u hu
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, vacOk])
    · intro a ha v2 hv2
      cases a with
      | isValue vv =>
          cases vv with
          | boolean b =>
              cases b with
              | true => exact ih1 hsig hclean0 v2 hv2
              | false =>
                  exact markDebt_list_clean _ (checkSeq sigs r { w with σ := σ' } rest)
                    (ih1 hsig hclean0) v2 hv2
          | undefined | null | number _ | str _ | obj _
          | descV _ | compl _ _ | listV _ => exact absurd hv2 (by simp [fallsOf])
      | anyValue cc =>
          cases cc with
          | bool =>
              exact markDebt_list_clean _ (checkSeq sigs r { w with σ := σ' } rest)
                (ih1 hsig hclean0) v2 hv2
          | undef | null | num | str | obj _ | desc | list =>
              exact absurd hv2 (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent => exact absurd hv2 (by simp [fallsOf])
  case case48 =>
    rename_i sigs r w x body rest hpop ts σ' hσ w₀ ih3 ih2 ih1
    intro hclean u hu
    have hclean0 : WorldListClean { w with σ := [] } :=
      ⟨hclean.1, by intro t ht; cases ht⟩
    have hcleanAny : WorldListClean
        { w with σ := [], Γ := (x, anyT) :: w.Γ } :=
      ⟨envListClean_cons hclean0.1 anyT_list_clean, hclean0.2⟩
    rw [checkSeq, hpop] at hu
    dsimp only at hu
    rw [hσ] at hu
    dsimp only at hu
    refine foldl_mergeTC_list_clean ts _ vacOk ?_ ?_ u hu
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, vacOk])
    · intro a ha v2 hv2
      cases a with
      | isValue vv =>
          cases vv with
          | listV vs => exact ih3 vs hsig hclean0 v2 hv2
          | undefined | null | boolean _ | number _ | str _ | obj _
          | descV _ | compl _ _ => exact absurd hv2 (by simp [fallsOf])
      | anyValue cc =>
          cases cc with
          | list => exact mergeTC_list_clean _ _ (ih2 hsig hclean0) (ih1 hsig hcleanAny) v2 hv2
          | undef | null | bool | num | str | obj _ | desc =>
              exact absurd hv2 (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent => exact absurd hv2 (by simp [fallsOf])
  case case55 =>
    rename_i sigs r w i rest d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16
      d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 ws hstep ih1
    intro hclean u hu
    rw [checkSeq, hstep] at hu
    · exact fork_list_clean i ws (fun u' => checkSeq sigs r u' rest)
        (fun u' hu' v hv => by
          have hcleanU : WorldListClean u' := by
            have h := step1_list_clean sigs i w hsig hclean
            rw [hstep] at h
            exact h u' hu'
          exact ih1 u' hsig hcleanU v hv) u hu
    all_goals assumption
  case case28 =>
    rename_i sigs r w c body rest ih4 ih3 ih2 ih1
    intro hclean u hu
    have hcleanGJ : WorldListClean
        { η := w.η, Γ := genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | TCResult.flows fb => fb.falls | TCResult.reject _ _ => [])
            (instrsWrites body), σ := w.σ } :=
      ⟨genericJoinEnv_list_clean hclean.1, hclean.2⟩
    have htail : ∀ (v : World), v ∈ fallsOf (checkSeq sigs r
        { η := w.η, Γ := genericJoinEnv w.η w.Γ (match checkSeq sigs r w body with
          | TCResult.flows fb => fb.falls | TCResult.reject _ _ => []) (instrsWrites body),
          σ := w.σ } rest) → WorldListClean v :=
      fun v hv => ih1 hsig hcleanGJ v hv
    rw [checkSeq] at hu
    refine markThrow_list_clean sigs c _ ?_ u hu
    exact checkRepeatWhileAux_list_clean sigs r w c body rest _ _ _ _ _
      (fun t => checkRepeatWhileCore_list_clean sigs r w c body rest
        (some (normalizeTy w.η t)) _ _ _ _ htail) (ih2 hsig hclean)
  case case45 =>
    rename_i sigs r w c body rest hpop ts σ' hσ _ _ _ _ ihr0 ihrjoin
    intro hclean u hu
    have hclean0 : WorldListClean { w with σ := σ' } := worldListClean_tail hclean hσ
    have hcleanGJ : WorldListClean
        { { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } :=
      ⟨genericJoinEnv_list_clean hclean0.1, hclean0.2⟩
    rw [checkSeq, hpop, hσ] at hu
    dsimp only at hu
    refine checkRepeatTestAux_list_clean sigs r
      { w with σ := σ' } c body rest ts
      (checkSeq sigs r { w with σ := σ' } body)
      (checkSeq sigs r
        ({ { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } : World)
        body)
      (fun _ => checkSeq sigs r { w with σ := σ' } rest)
      (fun _ => checkSeq sigs r
        ({ { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } : World)
        rest) ?_ ?_ ?_ u hu
    · intro v hv2
      exact checkRepeatWhileCore_list_clean sigs r
        { w with σ := σ' } c body rest none _ _ _ _
        (fun v hv => ihrjoin hsig hcleanGJ v hv) v hv2
    · intro t v hv2
      exact checkRepeatWhileCore_list_clean sigs r
        { w with σ := σ' } c body rest (some (normalizeTy w.η t)) _ _ _ _
        (fun v hv => ihrjoin hsig hcleanGJ v hv) v hv2
    · intro v hv2
      exact ihr0 hsig hclean0 v hv2
  case case30 =>
    rename_i sigs r w ex rest n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 S hsome ih
    intro hclean u hu
    rw [checkSeq, hsome] at hu
    · exact markThrow_list_clean _ _ _
        (ih hsig (worldListClean_σ_cons hclean
          (normalizeTy_list_clean
            (typeOfE_list_clean sigs hsig w.Γ hclean.1 hlit ex S hsome)))) u hu
    all_goals assumption

set_option maxHeartbeats 4000000 in
/-- THE WORLDS-FIXED INDUCTION, COMPLETE: the checker's fall worlds
    stay atom-fixed — under the sig table's own fixedness (the one
    statement-level hypothesis; every concrete table in the corpus
    satisfies it — their payloads are class atoms). -/

theorem checkSeq_worlds_fixed (sigs : SigTable) (r : Ty) (w : World)
    (seq : List Instr) (hsig : SigTableFixed w.η sigs) :
    WorldAtomsFixed w.η w →
    ∀ u ∈ fallsOf (checkSeq sigs r w seq), WorldAtomsFixed w.η u := by
  induction sigs, r, w, seq using checkSeq.induct
  case motive2 => rename_i sigs r w writes body rest site; exact
    (SigTableFixed w.η sigs → WorldAtomsFixed w.η w →
      ∀ u ∈ fallsOf (checkLoopFixed sigs r w writes body rest site),
        WorldAtomsFixed w.η u : Prop)
  case motive3 => rename_i η sigs r body writes σ Γ; exact (True : Prop)
  case motive4 => rename_i sigs r w x body rest elems; exact
    (SigTableFixed w.η sigs → WorldAtomsFixed w.η w →
      ∀ u ∈ fallsOf (checkForList sigs r w x body rest elems),
        WorldAtomsFixed w.η u : Prop)
  case case1 =>
    intro hfix u hu
    simp only [checkSeq, fallsOf] at hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hfix
    · exact absurd hmem (by simp)
  case case2 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro hfix u hu
    simp only [checkSeq, hσ, htm, fallsOf] at hu
    exact absurd hu (by simp)
  case case3 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro hfix u hu
    simp only [checkSeq, hσ, htm, fallsOf] at hu
    exact absurd hu (by simp)
  case case4 =>
    rename_i sigs r w tail hσ
    intro hfix u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    exact absurd hu (by simp)
  case case5 =>
    rename_i sigs r w t e rest hσ
    intro hfix u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    exact absurd hu (by simp)
  case case9 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case10 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case11 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case12 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case13 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case14 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case15 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case16 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case17 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case18 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case19 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case20 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case21 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case22 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case23 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case24 =>
    rename_i ih
    intro hfix u hu
    rw [checkSeq] at hu
    exact ih hsig hfix u hu
  case case6 =>
    rename_i sigs r w t e rest ts σ' hσ ih2 ih1
    intro hfix u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    -- the verdict fold: the booleans take the branches (ih1/ih2);
    -- any-bool merges both; the other atoms reject vacuously.
    have hfix' : WorldAtomsFixed w.η { w with σ := σ' } :=
      worlds_fixed_tail hfix hσ
    refine foldl_mergeTC_worlds_fixed ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w with σ := σ' } (t ++ rest)
        | .isValue (.boolean Bool.false) =>
            checkSeq sigs r { w with σ := σ' } (e ++ rest)
        | .anyValue .bool =>
            mergeTC (checkSeq sigs r { w with σ := σ' } (t ++ rest))
              (checkSeq sigs r { w with σ := σ' } (e ++ rest))
        | _ => .reject (.kIte t e) "kIte: verdict is not boolean") vacOk ?_ ?_ u hu
    · intro v hv; exact absurd hv (by simp [fallsOf, vacOk])
    · intro a ha
      cases a with
      | isValue bv =>
          cases bv with
          | boolean b =>
              cases b with
              | true => exact ih2 hsig hfix'
              | false => exact ih1 hsig hfix'
          | undefined | null | listV _ | number _ | str _ | obj _
          | descV _ | compl _ _ =>
              intro v hv; exact absurd hv (by simp [fallsOf])
      | anyValue c =>
          cases c with
          | bool =>
              intro v hv
              exact mergeTC_worlds_fixed _ _ (ih2 hsig hfix') (ih1 hsig hfix') v hv
          | _ => intro v hv; exact absurd hv (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent =>
          intro v hv; exact absurd hv (by simp [fallsOf])
  case case25 =>
    rename_i hguard ih
    intro hfix u hu
    rw [checkSeq, if_pos hguard] at hu
    exact ih hsig hfix u hu
  case case26 =>
    rename_i hnot hnone
    intro hfix u hu
    rw [checkSeq, if_neg hnot, hnone] at hu
    exact absurd hu (by simp [fallsOf])
  case case29 =>
    rename_i hnone
    intro hfix u hu
    rw [checkSeq, hnone] at hu
    · exact absurd hu (by simp [fallsOf])
    all_goals assumption
  case case30 =>
    rename_i sigs r w ex rest n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 S hsome ih
    intro hfix u hu
    rw [checkSeq, hsome] at hu
    · exact markThrow_worlds_fixed _ _ _
        (ih hsig (worlds_fixed_push hfix (normalizeTy_atoms_fixed w.η S))) u hu
    all_goals assumption
  case case31 =>
    rename_i sigs r w x rest f b dec hsome ih
    intro hfix u hu
    rw [checkSeq, hsome] at hu
    · exact fork_worlds_fixed (Instr.kTestVar x (Prim.pPred f b))
        (splitP1Und x b dec w) (fun u' => checkSeq sigs r u' rest)
        (fun u' hu' v hv =>
          (splitP1Und_worlds_eta x b dec w u' hu') ▸
            ih u' ((splitP1Und_worlds_eta x b dec w u' hu').symm ▸ hsig) (splitP1Und_worlds_fixed x b dec w hfix u' hu') v hv) u hu
    all_goals assumption
  case case32 =>
    rename_i sigs r w x rest f b hdec hnone
    intro hfix u hu
    simp only [checkSeq, hdec, hnone, fallsOf] at hu
    exact absurd hu (by simp)
  case case33 =>
    rename_i sigs r w x rest f b hdec S hsome ih
    intro hfix u hu
    simp only [checkSeq, hdec, hsome, fallsOf] at hu
    exact ih hsig (worlds_fixed_push hfix
      (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)) u hu
  case case7 =>
    rename_i sigs r w x rest hnone ih
    intro hfix u hu
    simp only [checkSeq, hnone, fallsOf] at hu
    exact ih hsig (worlds_fixed_push hfix
      (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)) u hu
  case case8 =>
    rename_i sigs r w x rest S hsome ih
    intro hfix u hu
    simp only [checkSeq, fallsOf, hsome] at hu
    exact fork_worlds_fixed (Instr.kEval (Expr.varNotPresent x))
      (split1 x [VTy.notPresent] w) (fun u' => checkSeq sigs r u' rest)
      (fun u' hu' v hv =>
        (split1_worlds_eta x [VTy.notPresent] w u' hu') ▸
          ih u' ((split1_worlds_eta x [VTy.notPresent] w u' hu').symm ▸ hsig) (split1_worlds_fixed x [VTy.notPresent] w
            (by intro a ha; rcases List.mem_singleton.mp ha with rfl; rfl) hfix u' hu') v hv) u hu
  case case27 =>
    rename_i sigs r w b f x rest hnot S hsome ih
    intro hfix u hu
    rw [checkSeq, if_neg hnot, hsome] at hu
    dsimp only at hu
    exact markThrow_worlds_fixed sigs
      (Expr.isBoolVal b (Expr.call f [Expr.nv x])) _
      (ih hsig (worlds_fixed_push hfix (normalizeTy_atoms_fixed w.η S))) u hu
  case case28 =>
    rename_i sigs r w c body rest ih4 ih3 ih2 ih1
    intro hfix u hu
    have hfixGJ : WorldAtomsFixed w.η
        { η := w.η, Γ := genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | TCResult.flows fb => fb.falls | TCResult.reject _ _ => [])
            (instrsWrites body), σ := w.σ } :=
      ⟨genericJoinEnv_atoms_fixed w.η w.Γ
        (match checkSeq sigs r w body with
         | TCResult.flows fb => fb.falls | TCResult.reject _ _ => [])
        (instrsWrites body) hfix.1, hfix.2⟩
    have htail : ∀ (v : World), v ∈ fallsOf (checkSeq sigs r
        { η := w.η, Γ := genericJoinEnv w.η w.Γ (match checkSeq sigs r w body with
          | TCResult.flows fb => fb.falls | TCResult.reject _ _ => []) (instrsWrites body),
          σ := w.σ } rest) → WorldAtomsFixed w.η v :=
      fun v hv => ih1 hsig hfixGJ v hv
    rw [checkSeq] at hu
    refine markThrow_worlds_fixed sigs c _ ?_ u hu
    exact checkRepeatWhileAux_worlds_fixed (η := w.η) sigs r w c body rest _ _ _ _ _
      (fun t => checkRepeatWhileCore_worlds_fixed (η := w.η) sigs r w c body rest
        (some (normalizeTy w.η t)) _ _ _ _ htail) (ih2 hsig hfix)
  case case34 =>
    rename_i sigs r w x rest dec hsome ih
    intro hfix u hu
    rw [checkSeq, hsome] at hu
    exact fork_worlds_fixed (Instr.kTestVar x (Prim.pIsNormalC))
      (splitP1 x dec w) (fun u' => checkSeq sigs r u' rest)
      (fun u' hu' v hv =>
        (splitP1_worlds_eta x dec w u' hu') ▸
          ih u' ((splitP1_worlds_eta x dec w u' hu').symm ▸ hsig) (splitP1_worlds_fixed x dec w hfix u' hu') v hv) u hu
  case case35 =>
    rename_i x rest hdec hnone
    intro hfix u hu
    rw [checkSeq, hdec, hnone] at hu
    exact absurd hu (by simp [fallsOf])
  case case36 =>
    rename_i sigs r w x rest hdec hsome ih
    intro hfix u hu
    rw [checkSeq, hdec, hsome] at hu
    exact ih hsig (worlds_fixed_push hfix
      (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)) u hu
  case case37 =>
    rename_i sigs r w x rest dec hsome ih
    intro hfix u hu
    rw [checkSeq, hsome] at hu
    exact fork_worlds_fixed (Instr.kTestVar x (Prim.pIsThrowC))
      (splitP1 x dec w) (fun u' => checkSeq sigs r u' rest)
      (fun u' hu' v hv =>
        (splitP1_worlds_eta x dec w u' hu') ▸
          ih u' ((splitP1_worlds_eta x dec w u' hu').symm ▸ hsig) (splitP1_worlds_fixed x dec w hfix u' hu') v hv) u hu
  case case38 =>
    rename_i x rest hdec hnone
    intro hfix u hu
    rw [checkSeq, hdec, hnone] at hu
    exact absurd hu (by simp [fallsOf])
  case case39 =>
    rename_i sigs r w x rest S hlook hdec ih
    intro hfix u hu
    rw [checkSeq, hdec, hlook] at hu
    exact ih hsig (worlds_fixed_push hfix
      (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)) u hu
  case case40 =>
    rename_i sigs r w x p rest ps htest hpred hnormal hthrow ih
    intro hfix u hu
    rw [checkSeq, htest] at hu
    · exact fork_worlds_fixed (Instr.kTestVar x p)
        (split1 x ps w) (fun u' => checkSeq sigs r u' rest)
        (fun u' hu' v hv =>
          (split1_worlds_eta x ps w u' hu') ▸
            ih u' ((split1_worlds_eta x ps w u' hu').symm ▸ hsig) (split1_worlds_fixed x ps w
              (testTypeP_atoms_fixed w.η p htest) hfix u' hu') v hv) u hu
    all_goals assumption
  case case41 =>
    rename_i sigs r w x p rest htest hlook hpred hnormal hthrow
    intro hfix u hu
    rw [checkSeq, htest, hlook] at hu
    · exact absurd hu (by simp [fallsOf])
    all_goals assumption
  case case42 =>
    rename_i sigs r w x p rest htest S hlook hpred hnormal hthrow ih
    intro hfix u hu
    rw [checkSeq, htest, hlook] at hu
    · exact ih hsig (worlds_fixed_push hfix
        (fun a ha => by rcases List.mem_singleton.mp ha with rfl; rfl)) u hu
    all_goals assumption
  case case43 =>
    rename_i sigs r w c body rest hpop
    intro hfix u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case44 =>
    rename_i sigs r w c body rest hpop hnil
    intro hfix u hu
    rw [checkSeq, hpop, hnil] at hu
    exact absurd hu (by simp [fallsOf])
  case case45 =>
    rename_i sigs r w c body rest hpop ts σ' hσ _ _ _ _ ihr0 ihrjoin
    intro hfix u hu
    have hfix0 : WorldAtomsFixed w.η { w with σ := σ' } := worlds_fixed_tail hfix hσ
    have hfixGJ : WorldAtomsFixed w.η
        { { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } :=
      ⟨genericJoinEnv_atoms_fixed w.η w.Γ _ _ hfix.1, hfix0.2⟩
    rw [checkSeq, hpop, hσ] at hu
    dsimp only at hu
    refine checkRepeatTestAux_worlds_fixed (η := w.η) sigs r
      { w with σ := σ' } c body rest ts
      (checkSeq sigs r { w with σ := σ' } body)
      (checkSeq sigs r
        ({ { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } : World)
        body)
      (fun _ => checkSeq sigs r { w with σ := σ' } rest)
      (fun _ => checkSeq sigs r
        ({ { w with σ := σ' } with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r { w with σ := σ' } body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } : World)
        rest) ?_ ?_ ?_ u hu
    · intro v hv2
      exact checkRepeatWhileCore_worlds_fixed (η := w.η) sigs r
        { w with σ := σ' } c body rest none _ _ _ _
        (fun v hv => ihrjoin hsig hfixGJ v hv) v hv2
    · intro t v hv2
      exact checkRepeatWhileCore_worlds_fixed (η := w.η) sigs r
        { w with σ := σ' } c body rest (some (normalizeTy w.η t)) _ _ _ _
        (fun v hv => ihrjoin hsig hfixGJ v hv) v hv2
    · intro v hv2
      exact ihr0 hsig hfix0 v hv2
  case case46 =>
    rename_i sigs r w c body rest hpop
    intro hfix u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case47 =>
    rename_i sigs r w x body rest hpop
    intro hfix u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case48 =>
    rename_i sigs r w x body rest hpop ts σ' hσ w₀ ih3 ih2 ih1
    intro hfix u hu
    have hfix0 : WorldAtomsFixed w.η { w with σ := [] } := ⟨hfix.1, by simp⟩
    have hfixAny : WorldAtomsFixed w.η
        { w with σ := [], Γ := (x, anyT) :: w.Γ } :=
      worlds_fixed_bind (η := w.η) hfix0
        (fun a ha => by
            simp only [anyT, anyOf, List.mem_map] at ha
            obtain ⟨c, -, rfl⟩ := ha
            rfl)
    rw [checkSeq, hpop] at hu
    dsimp only at hu
    rw [hσ] at hu
    dsimp only at hu
    refine foldl_mergeTC_worlds_fixed ts _ vacOk ?_ ?_ u hu
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, vacOk])
    · intro a ha v2 hv2
      cases a with
      | isValue vv =>
          cases vv with
          | listV vs => exact ih3 vs hsig hfix0 v2 hv2
          | undefined | null | boolean _ | number _ | str _ | obj _
          | descV _ | compl _ _ => exact absurd hv2 (by simp [fallsOf])
      | anyValue cc =>
          cases cc with
          | list => exact mergeTC_worlds_fixed _ _ (ih2 hsig hfix0) (ih1 hsig hfixAny) v2 hv2
          | undef | null | bool | num | str | obj _ | desc =>
              exact absurd hv2 (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent => exact absurd hv2 (by simp [fallsOf])
  case case49 =>
    rename_i hpop hnil
    intro hfix u hu
    rw [checkSeq, hpop, hnil] at hu
    exact absurd hu (by simp [fallsOf])
  case case50 =>
    rename_i sigs r w x body rest hpop
    intro hfix u hu
    simp only [checkSeq, hpop, fallsOf] at hu
    exact absurd hu (by simp)
  case case51 =>
    rename_i sigs r w x elems body rest ih
    intro hfix u hu
    simp only [checkSeq, fallsOf] at hu
    exact ih hsig hfix u hu
  case case52 =>
    rename_i sigs r w rest hσ
    intro hfix u hu
    simp only [checkSeq, hσ, fallsOf] at hu
    exact absurd hu (by simp)
  case case53 =>
    rename_i sigs r w rest ts σ' hσ ih1
    intro hfix u hu
    have hfix0 : WorldAtomsFixed w.η { w with σ := σ' } := worlds_fixed_tail hfix hσ
    rw [checkSeq, hσ] at hu
    dsimp only at hu
    refine foldl_mergeTC_worlds_fixed ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) => checkSeq sigs r { w with σ := σ' } rest
        | .isValue (.boolean Bool.false) | .anyValue .bool =>
            markDebt "assert obligation not discharged"
              (checkSeq sigs r { w with σ := σ' } rest)
        | _ => .reject .kAssert "assert: verdict is not boolean") vacOk ?_ ?_ u hu
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, vacOk])
    · intro a ha v2 hv2
      cases a with
      | isValue vv =>
          cases vv with
          | boolean b =>
              cases b with
              | true => exact ih1 hsig hfix0 v2 hv2
              | false => exact markDebt_worlds_fixed _ _ (ih1 hsig hfix0) v2 hv2
          | undefined | null | number _ | str _ | obj _
          | descV _ | compl _ _ | listV _ => exact absurd hv2 (by simp [fallsOf])
      | anyValue cc =>
          cases cc with
          | bool => exact markDebt_worlds_fixed _ _ (ih1 hsig hfix0) v2 hv2
          | undef | null | num | str | obj _ | desc | list =>
              exact absurd hv2 (by simp [fallsOf])
      | complN _ | complT | desc _ | notPresent => exact absurd hv2 (by simp [fallsOf])
  case case54 =>
    rename_i sigs r w i rest hstep
    intro hfix u hu
    simp only [checkSeq, hstep, fallsOf] at hu
    exact absurd hu (by simp)
  case case55 =>
    rename_i sigs r w i rest d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16
      d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 ws hstep ih1
    intro hfix u hu
    rw [checkSeq, hstep] at hu
    · exact fork_worlds_fixed i ws (fun u' => checkSeq sigs r u' rest)
        (fun u' hu' v hv => by
          have hueta : u'.η = w.η := by
            have h := step1_worlds_eta sigs i w u'
            rw [hstep] at h
            exact h hu'
          have hfixU : WorldAtomsFixed u'.η u' := by
            have h := step1_worlds_fixed w.η sigs i w hsig hfix
            rw [hstep] at h
            exact hueta.symm ▸ h u' hu'
          exact hueta ▸ ih1 u' (hueta.symm ▸ hsig) hfixU v hv) u hu
    all_goals assumption
  case case56 =>
    rename_i sigs r w writes body rest site Γstar site' why hbody ih2 ih1
    intro hsig hfix u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.reject site' why := hbody
    simp only [checkLoopFixed, hb, fallsOf] at hu
    exact absurd hu (by simp)
  case case57 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks fr hrest
      ih3 ih2 ih1
    intro hsig hfix u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    have hr : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs r
            body writes w.σ) (bigBound body) w.Γ) fb.falls writes,
          σ := w.σ } rest
        = TCResult.flows fr := hrest
    have hfixJ : WorldAtomsFixed w.η
        { w with Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs r
            body writes w.σ) (bigBound body) w.Γ) fb.falls writes } :=
      ⟨loopJoinEnv_atoms_fixed w.η (iterRound (joinRound w.η sigs r
        body writes w.σ) (bigBound body) w.Γ) fb.falls writes
        ((iterRound_atoms_fixed (η := w.η) (sigs := sigs) (r := r)
          (body := body) (writes := writes) (σ := w.σ) w.Γ
          (bigBound body) hfix).1), hfix.2⟩
    simp only [checkLoopFixed, hb, hstacks, hr, fallsOf] at hu
    exact ih1 hsig hfixJ u (by rw [hr]; exact hu)
  case case58 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks hrest
      ih3 ih2 ih1
    intro hsig hfix u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, hstacks] at hu
    cases hres : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η Γstar fb.falls writes, σ := w.σ } rest with
    | flows fr => exact absurd hres (hrest fr)
    | reject s why =>
        rw [hres] at hu
        exact absurd hu (by simp [fallsOf])
  case case59 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks ih2 ih1
    intro hsig hfix u hu
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, if_neg hstacks, fallsOf] at hu
    exact absurd hu (by simp)
  case case60 =>
    rename_i η sigs r body writes σ Γ a hbody ih1
    exact True.intro
  case case61 =>
    rename_i η sigs r body writes σ Γ s why hbody ih1
    exact True.intro
  case case62 =>
    rename_i sigs r w x body rest ih
    intro hsig hfix u hu
    simp only [checkForList, fallsOf] at hu
    exact ih hsig hfix u hu
  case case63 =>
    rename_i sigs r w x body rest v0 vs' site why hblock ih
    intro hsig hfix u hu
    simp only [checkForList, hblock, fallsOf] at hu
    exact absurd hu (by simp)
  case case64 =>
    rename_i sigs r w x body rest v0 vs' fb hblock ih2 ih1
    intro hsig hfix u hu
    simp only [checkForList, hblock] at hu
    refine foldl_mergeTC_worlds_fixed fb.falls
      (fun u => checkForList sigs r u x body rest vs') noFlows ?_ ?_ u hu
    · exact fun v' hv' => absurd hv' (by simp [fallsOf, noFlows])
    · intro u2 hu2 v2 hv2
      have hueta : u2.η = w.η :=
        checkSeq_falls_eta sigs r w (.kEval (.const v0) :: .kSet x :: body) u2
          (by rw [hblock]; exact hu2)
      have hfixU : WorldAtomsFixed u2.η u2 :=
        hueta.symm ▸ ih2 hsig hfix u2 (by rw [hblock]; exact hu2)
      exact hueta ▸ ih1 u2 (hueta.symm ▸ hsig) hfixU v2 hv2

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

/-! ## The fuel sufficiency (the user's finiteness argument).

`checkLoopIter`'s fuel at the kForStart call site is the USER'S
BOUND `((x :: instrsWrites body).length * 16 + 8)`. The design
directive: the fuel encodes the finiteness argument — the join
rounds converge within the bound at ANY world. This is the gate
for the whole kForStart specialization family:

- the motive2 (the loop's domination at the UNIVERSAL fuel) is
  only true in the RELAXED form (a fuel-exhausted reject is a
  correct more-precise verdict — the refined's smaller bindings
  legitimately take more rounds);
- at the kForStart the fuel is the FIXED bound, where the
  sufficiency excludes the reject — this is what lifts the
  relaxed loop domination back to the STRICT merge domination
  (mergeTC's reject is ABSORBING, so an exhausted iter would
  reject the whole kForStart-merge).

The sufficiency's proof shape (the user's rounds-growth argument):
every unstable round STRICTLY grows the join (some written
variable's binding gains an atom), and the growth is bounded by
the writes' atom potential, giving the rounds-count bound. The
two lemmas below are the named skeleton. -/

/-- The join-round growth measure: the total atom count of the
    written variables' bindings. -/
def joinRoundsMeasure (Γ : TyEnv) (xs : List «String») : Nat :=
  xs.foldl (fun acc x => acc + ((tyLookup Γ x).getD []).length) 0

/-- NAMED: the fuel sufficiency at the user's bound — the join
    rounds converge within `((x :: instrsWrites body).length * 16 + 8)`
    at ANY world (the rounds-growth argument: each unstable round
    strictly grows the measure, and the measure's growth is bounded
    by the writes' atom potential). -/
def FuelSufficient (sigs : SigTable) (r : Ty) (x : «String»)
    (body rest : List Instr) : Prop :=
  ∀ (w : World),
    checkLoopIter sigs r w (x :: instrsWrites body) body rest
        (Instr.kForStart x body)
        ((x :: instrsWrites body).length * 16 + 8)
      ≠ TCResult.reject (Instr.kForStart x body)
        "loop invariant did not stabilize"

/-- The merge's reject-decomposition. -/
theorem mergeTC_reject_elim {init res : TCResult} {s : Instr} {why : String}
    (h : mergeTC init res = TCResult.reject s why) :
    init = TCResult.reject s why ∨ res = TCResult.reject s why := by
  cases init with
  | reject s1 w1 =>
      left
      simpa [mergeTC] using h
  | flows f =>
      cases res with
      | reject s2 w2 =>
          right
          simpa [mergeTC] using h
      | flows f2 =>
          exact absurd h (by simp [mergeTC])

/-- The fold with a rejecting seed keeps it verbatim. -/
theorem foldl_mergeTC_reject_keep {α : Type} {J : α → TCResult} :
    ∀ (ws : List α) (s : Instr) (w : String),
      ws.foldl (fun acc a => mergeTC acc (J a)) (TCResult.reject s w)
        = TCResult.reject s w := by
  intro ws
  induction ws with
  | nil => intro s w; rfl
  | cons a ws ih =>
      intro s w
      rw [List.foldl_cons]
      have habs : mergeTC (TCResult.reject s w) (J a)
          = TCResult.reject s w := by
        cases J a <;> rfl
      rw [habs]
      exact ih s w

/-- The fold's reject-decomposition: a foldl of merges that
    rejects carries the site/message of SOME component's own
    reject (the merge propagates the first reject verbatim). -/
theorem foldl_mergeTC_reject_elim {α : Type} {J : α → TCResult} :
    ∀ (ws : List α) (init : TCResult) (s : Instr) (why : String),
      ws.foldl (fun acc a => mergeTC acc (J a)) init
        = TCResult.reject s why →
      (∃ s' why', init = TCResult.reject s' why') ∨
      (∃ a, a ∈ ws ∧ J a = TCResult.reject s why) := by
  intro ws
  induction ws with
  | nil =>
      intro init s why h
      exact Or.inl (by cases init with
        | reject s' w' => exact ⟨s', w', rfl⟩
        | flows f => exact absurd h (by simp))
  | cons a ws ih =>
      intro init s why h
      rw [List.foldl_cons] at h
      obtain hinit | hwit := ih (mergeTC init (J a)) s why h
      · obtain ⟨s', w', hinit⟩ := hinit
        obtain hinit2 | hJa := mergeTC_reject_elim hinit
        · exact Or.inl ⟨s', w', hinit2⟩
        · rw [hinit] at h
          rw [foldl_mergeTC_reject_keep ws s' w'] at h
          injection h with h1 h2
          exact Or.inr ⟨a, List.mem_cons_self ..,
            h2 ▸ h1 ▸ hJa⟩
      · obtain ⟨a', ha', hJ'⟩ := hwit
        exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', hJ'⟩

/-- The repeat-Core's reject-site bound: the Core's reject-sites
    are the kRepeatWhile head or the entries' own sites. -/
theorem checkRepeatWhileCore_site {sigs : SigTable} {r : Ty} {w : World}
    {c : Expr} {body rest : List Instr} {entryTy : Option Ty}
    {be bi : TCResult} {te : Unit → TCResult} {ti : Unit → TCResult}
    (hbe : ∀ s why, be = TCResult.reject s why → ifuel s ≤ sfuel body)
    (hbi : ∀ s why, bi = TCResult.reject s why → ifuel s ≤ sfuel body)
    (hti : ∀ s why, ti () = TCResult.reject s why → ifuel s ≤ sfuel rest)
    (s : Instr) (why : String)
    (h : checkRepeatWhileCore sigs r w c body rest entryTy be bi te ti
      = TCResult.reject s why) :
    ifuel s ≤ sfuel (Instr.kRepeatWhile c body :: rest) := by
  unfold checkRepeatWhileCore at h
  cases hσ : w.σ with
  | cons t σ' =>
      rw [hσ] at h
      injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
  | nil =>
      rw [hσ] at h
      dsimp only at h
      cases het : entryTy with
      | none =>
          rw [het] at h
          injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
      | some t =>
          rw [het] at h
          dsimp only at h
          by_cases htm : tmoves t [.anyValue .bool] = true
          · rw [if_pos htm] at h
            cases hbe1 : be with
            | reject s1 w1 =>
                rw [hbe1] at h
                injection h with h1 h2
                have hkr : ifuel (Instr.kRepeatWhile c body) = sfuel body + 2 := rfl
                have hk : sfuel body ≤ ifuel (Instr.kRepeatWhile c body)
                    + sfuel rest := by rw [hkr]; omega
                exact Nat.le_trans (h1 ▸ hbe s1 w1 hbe1) hk
            | flows fb =>
                rw [hbe1] at h
                dsimp only at h
                by_cases hstacks : worldsStacksEmpty fb.falls = true
                · rw [if_pos hstacks] at h
                  cases hty : typeOfE sigs
                      (genericJoinEnv w.η w.Γ fb.falls (instrsWrites body)) c with
                  | none =>
                      rw [hty] at h
                      injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | some tj =>
                      rw [hty] at h
                      dsimp only at h
                      by_cases htm2 : tmoves tj [.anyValue .bool] = true
                      · rw [if_pos htm2] at h
                        cases hbi1 : bi with
                        | reject s2 w2 =>
                            rw [hbi1] at h
                            injection h with h1 h2
                            have hkr : ifuel (Instr.kRepeatWhile c body) = sfuel body + 2 := rfl
                            have hk : sfuel body ≤ ifuel (Instr.kRepeatWhile c body)
                                + sfuel rest := by rw [hkr]; omega
                            exact Nat.le_trans (h1 ▸ hbi s2 w2 hbi1) hk
                        | flows fj =>
                            rw [hbi1] at h
                            dsimp only at h
                            by_cases hstab : (worldsStacksEmpty fj.falls &&
                                envGenericStable w.η
                                (genericJoinEnv w.η w.Γ fb.falls
                                (instrsWrites body)) fj.falls
                                (instrsWrites body)) = true
                            · rw [if_pos hstab] at h
                              by_cases hbot : boolOnlyTrue tj = true
                              · rw [if_pos hbot] at h
                                exact absurd h (by simp)
                              · rw [if_neg hbot] at h
                                cases hfr : ti () with
                                | reject s3 w3 =>
                                    rw [hfr] at h
                                    injection h with h1 h2
                                    exact Nat.le_trans (h1 ▸ hti s3 w3 hfr)
                                      (Nat.le_add_left _ _)
                                | flows fr => rw [hfr] at h; exact absurd h (by simp)
                            · rw [if_neg hstab] at h
                              injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                      · rw [if_neg htm2] at h
                        injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                · rw [if_neg hstacks] at h
                  injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
          · rw [if_neg htm] at h
            injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]

/-- The repeat-Aux's reject-site bound. -/
theorem checkRepeatWhileAux_site {sigs : SigTable} {r : Ty} {w : World}
    {c : Expr} {body rest : List Instr} {entryTy : Option Ty}
    {be bi : TCResult} {te : Unit → TCResult} {ti : Unit → TCResult}
    (hbe : ∀ s why, be = TCResult.reject s why → ifuel s ≤ sfuel body)
    (hbi : ∀ s why, bi = TCResult.reject s why → ifuel s ≤ sfuel body)
    (hti : ∀ s why, ti () = TCResult.reject s why → ifuel s ≤ sfuel rest)
    (hte : ∀ s why, te () = TCResult.reject s why → ifuel s ≤ sfuel rest)
    (s : Instr) (why : String)
    (h : checkRepeatWhileAux sigs r w c body rest entryTy be bi te ti
      = TCResult.reject s why) :
    ifuel s ≤ sfuel (Instr.kRepeatWhile c body :: rest) := by
  have hcore : ∀ (et : Option Ty) (s : Instr) (why : String),
      checkRepeatWhileCore sigs r w c body rest et be bi te ti
        = TCResult.reject s why →
        ifuel s ≤ sfuel (Instr.kRepeatWhile c body :: rest) :=
    fun et s why h => checkRepeatWhileCore_site hbe hbi hti s why h
  unfold checkRepeatWhileAux at h
  cases hσ : w.σ with
  | cons t σ' =>
      rw [hσ] at h
      injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
  | nil =>
      rw [hσ] at h
      dsimp only at h
      cases het : entryTy with
      | none =>
          rw [het] at h
          injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]
      | some t =>
          rw [het] at h
          dsimp only at h
          by_cases htm : tmoves (normalizeTy w.η t) [.anyValue .bool] = true
          · rw [if_pos htm] at h
            obtain hinit | hwit := foldl_mergeTC_reject_elim
              (normalizeTy w.η t) vacOk s why h
            · obtain ⟨s', w', hinit⟩ := hinit
              exact absurd hinit (by simp [vacOk])
            · obtain ⟨a, ha, hJa⟩ := hwit
              cases a with
              | isValue bv =>
                  cases bv with
                  | boolean b =>
                      cases b with
                      | true =>
                          dsimp only at hJa
                          exact hcore (some (normalizeTy w.η t)) s why hJa
                      | false =>
                          dsimp only at hJa
                          exact Nat.le_trans (hte s why hJa)
                            (Nat.le_add_left _ _)
                  | undefined | null | number _ | str _ | obj _
                  | listV _ | descV _ | compl _ _ =>
                      dsimp only at hJa
                      injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
              | complN _ | complT | desc _ | notPresent =>
                  injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
              | anyValue cc =>
                  cases cc with
                  | bool =>
                      obtain hl | hr := mergeTC_reject_elim hJa
                      · exact hcore (some (normalizeTy w.η t)) s why hl
                      · exact Nat.le_trans (hte s why hr) (Nat.le_add_left _ _)
                  | undef => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | null => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | num => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | str => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | list => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | obj _ => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
                  | desc => injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
          · rw [if_neg htm] at h
            injection h with h1 h2; rw [← h1]; simp [ifuel, sfuel]

/-- markThrow passes a reject through unchanged. -/
theorem markThrow_reject_passthrough {sigs : SigTable} {ex : Expr}
    {X : TCResult} {s : Instr} {why : String}
    (h : markThrow sigs ex X = TCResult.reject s why) :
    X = TCResult.reject s why := by
  cases X with
  | reject s1 w1 => exact h
  | flows f => exact absurd h (by simp [markThrow])

/-- The repeat-TestAux's reject-site bound. -/
theorem checkRepeatTestAux_site {sigs : SigTable} {r : Ty} {w : World}
    {c : Expr} {body rest : List Instr} {ts : Ty}
    {be bi : TCResult} {te : Unit → TCResult} {ti : Unit → TCResult}
    (hbe : ∀ s why, be = TCResult.reject s why → ifuel s ≤ sfuel body)
    (hbi : ∀ s why, bi = TCResult.reject s why → ifuel s ≤ sfuel body)
    (hti : ∀ s why, ti () = TCResult.reject s why → ifuel s ≤ sfuel rest)
    (hte : ∀ s why, te () = TCResult.reject s why → ifuel s ≤ sfuel rest)
    (s : Instr) (why : String)
    (h : checkRepeatTestAux sigs r w c body rest ts be bi te ti
      = TCResult.reject s why) :
    ifuel s ≤ sfuel (Instr.kRepeatTest c body :: rest) := by
  have hcore : ∀ (et : Option Ty) (s : Instr) (why : String),
      checkRepeatWhileCore sigs r w c body rest et be bi te ti
        = TCResult.reject s why →
        ifuel s ≤ sfuel (Instr.kRepeatWhile c body :: rest) :=
    fun et s why hC => checkRepeatWhileCore_site hbe hbi hti s why hC
  rw [checkRepeatTestAux] at h
  -- the boolBranchTC fold
  obtain hinit | hwit := foldl_mergeTC_reject_elim ts vacOk s why h
  · obtain ⟨s', w', hinit⟩ := hinit
    exact absurd hinit (by simp [vacOk])
  · obtain ⟨a, ha, hJa⟩ := hwit
    cases a with
    | isValue bv =>
        cases bv with
        | boolean b =>
            cases b with
            | true =>
                dsimp only at hJa
                cases hty : typeOfE sigs w.Γ c with
                | none =>
                    rw [hty] at hJa
                    dsimp only at hJa
                    exact Nat.le_trans (hcore none s why hJa)
                      (by simp [sfuel, ifuel])
                | some t =>
                    rw [hty] at hJa
                    dsimp only at hJa
                    exact Nat.le_trans (hcore (some (normalizeTy w.η t)) s why hJa)
                      (by simp [sfuel, ifuel])
            | false =>
                dsimp only at hJa
                exact Nat.le_trans (hte s why hJa) (Nat.le_add_left _ _)
        | undefined | null | number _ | str _ | obj _
        | listV _ | descV _ | compl _ _ =>
            dsimp only at hJa
            injection hJa with h1 h2
            rw [← h1]
            simp [ifuel, sfuel]
    | complN _ | complT | desc _ | notPresent =>
        dsimp only at hJa
        injection hJa with h1 h2
        rw [← h1]
        simp [ifuel, sfuel]
    | anyValue cc =>
        cases cc with
        | bool =>
            dsimp only at hJa
            obtain hl | hr := mergeTC_reject_elim hJa
            · cases hty : typeOfE sigs w.Γ c with
              | none =>
                  rw [hty] at hl
                  dsimp only at hl
                  exact Nat.le_trans (hcore none s why hl)
                    (by simp [sfuel, ifuel])
              | some t =>
                  rw [hty] at hl
                  dsimp only at hl
                  exact Nat.le_trans (hcore (some (normalizeTy w.η t)) s why hl)
                    (by simp [sfuel, ifuel])
            · exact Nat.le_trans (hte s why hr) (Nat.le_add_left _ _)
        | undef | null | num | str | list | obj _ | desc =>
            dsimp only at hJa
            injection hJa with h1 h2
            rw [← h1]
            simp [ifuel, sfuel]

/-- markDebt passes a reject through unchanged. -/
theorem markDebt_reject_passthrough {X : TCResult} {s : Instr} {why : String}
    (h : markDebt why X = TCResult.reject s why') :
    X = TCResult.reject s why' := by
  cases X with
  | reject s1 w1 => exact h
  | flows f => exact absurd h (by simp [markDebt])

/-! ## The reject-site provenance (the message-distinctness
layer's foundation).

Every reject the checker produces carries a site drawn from the
instruction sequence being checked (the head instruction of an
arm, an instruction of a sub-sequence, or a propagated site from
a sub-check) — and the site's ifuel is bounded by the sequence's
sfuel. This is the foundation for the bridge's message-
distinctness hypotheses (hmsgB/hmsgT of
checkLoopIter_reject_descend): the body's own reject with the
OUTER kForStart's site is impossible — the site's ifuel
(sfuel body + 4) strictly exceeds every site the body's check
can produce (bounded by sfuel body).

The proof is the 64-case mutual induction (the same shape as
checkSeq_falls_eta/checkSeq_resCongr): each arm's reject-sites
are either the head instruction (ifuel head <= sfuel (head ::
rest) by sfuel_cons) or propagated from a sub-check
(t ++ rest / e ++ rest / the repeat bodies / the for-each
blocks), whose sfuel is bounded by the arm's ifuel via the
sfuel-arithmetic (e.g. sfuel (t ++ rest) = sfuel t + sfuel rest
<= sfuel (kIte t e) + sfuel rest = sfuel (kIte t e :: rest)). -/

set_option maxHeartbeats 4000000 in
/-- The reject-site provenance: the site's ifuel is bounded by
    the checked sequence's sfuel. -/
theorem checkSeq_reject_site_bound (sigs : SigTable) (r : Ty)
    (w : World) (seq : List Instr) :
    ∀ (s : Instr) (why : String),
      checkSeq sigs r w seq = TCResult.reject s why →
      ifuel s ≤ sfuel seq := by
  induction sigs, r, w, seq using checkSeq.induct
  case motive2 =>
    rename_i sigs r w writes body rest site
    exact (∀ (s : Instr) (why : String),
      checkLoopFixed sigs r w writes body rest site
        = TCResult.reject s why →
        ifuel s ≤ Nat.max (ifuel site) (sfuel body + sfuel rest) : Prop)
  case motive3 => rename_i η sigs r body writes σ Γ; exact (True : Prop)
  case motive4 =>
    rename_i sigs r w x body rest elems
    exact (∀ (s : Instr) (why : String),
      checkForList sigs r w x body rest elems
        = TCResult.reject s why →
        ifuel s ≤ sfuel body + sfuel rest + 3 : Prop)
  case case1 =>
    rename_i sigs r w
    intro s why h
    simp only [checkSeq] at h
    exact absurd h (by simp)
  case case2 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro s why h
    simp only [checkSeq, hσ, htm] at h
    exact absurd h (by simp)
  case case3 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro s why h
    simp only [checkSeq, hσ, htm] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case4 =>
    rename_i sigs r w tail hσ
    intro s why h
    simp only [checkSeq, hσ] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case5 =>
    rename_i sigs r w t e rest hσ
    intro s why h
    simp only [checkSeq, hσ] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case6 =>
    rename_i sigs r w t e rest ts σ' hσ ih2 ih1
    intro s why h
    simp only [checkSeq, hσ] at h
    obtain hinit | hwit := foldl_mergeTC_reject_elim ts vacOk s why h
    · obtain ⟨s', w', hinit⟩ := hinit
      exact absurd hinit (by simp [vacOk])
    · obtain ⟨a, ha, hJa⟩ := hwit
      cases a with
      | isValue bv =>
          cases bv with
          | boolean b =>
              cases b with
              | true =>
                  have hk : ifuel (Instr.kIte t e) = sfuel t + sfuel e + 2 := rfl
                  exact Nat.le_trans (ih2 s why hJa)
                    (Nat.le_trans (sfuel_append t rest)
                      (by rw [sfuel_cons, hk]; omega))
              | false =>
                  have hk : ifuel (Instr.kIte t e) = sfuel t + sfuel e + 2 := rfl
                  exact Nat.le_trans (ih1 s why hJa)
                    (Nat.le_trans (sfuel_append e rest)
                      (by rw [sfuel_cons, hk]; omega))
          | undefined | null | number _ | str _ | obj _
          | listV _ | descV _ | compl _ _ =>
              injection hJa with h1 h2
              rw [← h1]
              simp [ifuel, sfuel]
      | complN p =>
          injection hJa with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
      | complT =>
          injection hJa with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
      | anyValue cc =>
          cases cc with
          | bool =>
              obtain hl | hr := mergeTC_reject_elim hJa
              · have hk : ifuel (Instr.kIte t e) = sfuel t + sfuel e + 2 := rfl
                exact Nat.le_trans (ih2 s why hl)
                  (Nat.le_trans (sfuel_append t rest)
                    (by rw [sfuel_cons, hk]; omega))
              · have hk : ifuel (Instr.kIte t e) = sfuel t + sfuel e + 2 := rfl
                exact Nat.le_trans (ih1 s why hr)
                  (Nat.le_trans (sfuel_append e rest)
                    (by rw [sfuel_cons, hk]; omega))
          | undef | null | num | str | list | obj _ | desc =>
              injection hJa with h1 h2
              rw [← h1]
              simp [ifuel, sfuel]
      | desc fs =>
          injection hJa with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
      | notPresent =>
          injection hJa with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
  case case7 =>
    rename_i sigs r w x rest hnone ih
    intro s why h
    rw [checkSeq, hnone] at h
    exact Nat.le_trans (ih s why h) (Nat.le_add_left _ _)
  case case8 =>
    rename_i sigs r w x rest S hsome ih
    intro s why h
    rw [checkSeq, hsome] at h
    dsimp only at h
    cases hne : split1 x [.notPresent] w with
    | nil =>
        rw [hne] at h
        rw [forkTC] at h
        injection h with h1 h2
        rw [← h1]
        simp [ifuel, sfuel]
    | cons u us =>
        rw [hne] at h
        simp only [forkTC] at h
        obtain hinit | hwit := foldl_mergeTC_reject_elim
          (u :: us) noFlows s why h
        · obtain ⟨s', w', hinit⟩ := hinit
          exact absurd hinit (by simp [noFlows])
        · obtain ⟨u', hu', hJu'⟩ := hwit
          exact Nat.le_trans (ih u' s why hJu') (Nat.le_add_left _ _)
  case case9 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).isObject) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).isObject))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsObj) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case10 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).isNotObject) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).isNotObject))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsNotObj) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case11 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).isNotUndefined) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).isNotUndefined))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsNotU) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case12 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).isU) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).isU))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsU) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case13 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).hasCall) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).hasCall))
      have hk2 : ifuel (Instr.kTestVar x Prim.pHasCall) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case14 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).hasCtor) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).hasCtor))
      have hk2 : ifuel (Instr.kTestVar x Prim.pHasCtor) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case15 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.nv x).isNull) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.nv x).isNull))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsNull) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case16 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isNullOrUnd (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isNullOrUnd (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x Prim.pNullOrUnd) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case17 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isBoolVal Bool.true (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isBoolVal Bool.true (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsTrue) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case18 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isBoolVal Bool.false (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isBoolVal Bool.false (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsFalse) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case19 =>
    rename_i sigs r w sstr x rest ih
    intro site why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih site why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isStrVal sstr (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isStrVal sstr (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x (Prim.pIsStr sstr)) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case20 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isNormalC (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isNormalC (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsNormalC) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case21 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isThrowC (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isThrowC (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsThrowC) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case22 =>
    rename_i sigs r w x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isCompletion (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isCompletion (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x Prim.pIsCompletion) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case23 =>
    rename_i sigs r w ty x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.isType ty (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.isType ty (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x (Prim.pIsType ty)) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case24 =>
    rename_i sigs r w nm x rest ih
    intro s why h
    rw [checkSeq] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval (Expr.hasField nm (Expr.nv x))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel (Expr.hasField nm (Expr.nv x))))
      have hk2 : ifuel (Instr.kTestVar x (Prim.pHasField nm)) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case25 =>
    rename_i sigs r w b f x rest hguard ih
    intro s why h
    rw [checkSeq, if_pos hguard] at h
    exact Nat.le_trans (ih s why h) (by
      have hk : 1 ≤ ifuel (Instr.kEval
          (Expr.isBoolVal b (Expr.call f [Expr.nv x]))) :=
        Nat.succ_le_succ (Nat.zero_le (efuel
          (Expr.isBoolVal b (Expr.call f [Expr.nv x]))))
      have hk2 : ifuel (Instr.kTestVar x (Prim.pPred f b)) = 1 := rfl
      rw [sfuel_cons, sfuel_cons]; omega)
  case case26 =>
    rename_i hnot hnone
    intro s why h
    rw [checkSeq, if_neg hnot, hnone] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case27 =>
    rename_i sigs r w b f x rest hnot S hsome ih
    intro s why h
    rw [checkSeq, if_neg hnot, hsome] at h
    dsimp only at h
    -- markThrow passes a reject through unchanged
    cases hres : checkSeq sigs r
        { w with σ := normalizeTy w.η S :: w.σ } rest with
    | reject s1 w1 =>
        simp only [markThrow, hres] at h
        injection h with h1 h2
        exact Nat.le_trans (h1 ▸ ih s1 w1 hres) (Nat.le_add_left _ _)
    | flows f =>
        simp only [markThrow, hres] at h
        exact absurd h (by simp)
  case case28 =>
    rename_i sigs r w c body rest ih4 ih3 ih2 ih1
    intro s why h
    rw [checkSeq] at h
    -- cast to the exact record form so the cases-equation can rewrite h
    have hcast : markThrow sigs c
        (checkRepeatWhileAux sigs r w c body rest
          (typeOfE sigs w.Γ c)
          (checkSeq sigs r w body)
          (checkSeq sigs r
            { w with Γ := (genericJoinEnv w.η w.Γ
              (match checkSeq sigs r w body with
               | .flows fb => fb.falls
               | .reject _ _ => []) (instrsWrites body)) }
            body)
          (fun _ => checkSeq sigs r w rest)
          (fun _ => checkSeq sigs r
            { w with Γ := (genericJoinEnv w.η w.Γ
              (match checkSeq sigs r w body with
               | .flows fb => fb.falls
               | .reject _ _ => []) (instrsWrites body)) }
            rest)) = TCResult.reject s why := h
    cases hres : checkRepeatWhileAux sigs r w c body rest
        (typeOfE sigs w.Γ c)
        (checkSeq sigs r w body)
        (checkSeq sigs r
          { w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) }
          body)
        (fun _ => checkSeq sigs r w rest)
        (fun _ => checkSeq sigs r
          { w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) }
          rest) with
    | reject s1 w1 =>
        rw [hres] at hcast
        simp only [markThrow] at hcast
        injection hcast with h1 h2
        exact h1 ▸ checkRepeatWhileAux_site
          (fun s' why' hR => ih4 s' why' hR)
          (fun s' why' hR => ih3 s' why' hR)
          (fun s' why' hR => ih1 s' why' hR)
          (fun s' why' hR => ih2 s' why' hR) s1 w1 hres
    | flows f =>
        rw [hres] at hcast
        simp only [markThrow] at hcast
        exact absurd hcast (by simp)
  case case29 =>
    rename_i hnone
    intro s why h
    rw [checkSeq, hnone] at h
    · dsimp only at h
      injection h with h1 h2
      rw [← h1]
      simp [ifuel, sfuel]
    all_goals assumption
  case case30 =>
    rename_i sigs r w rest hsome ih
    intro s why h
    rw [checkSeq, hsome] at h
    · dsimp only at h
      exact Nat.le_trans (ih s why (markThrow_reject_passthrough h))
        (Nat.le_add_left _ _)
    all_goals assumption
  case case31 =>
    rename_i sigs r w x rest f b dec hsome ih
    intro s why h
    rw [checkSeq, hsome] at h
    dsimp only at h
    cases hne : splitP1Und x b dec w with
    | nil =>
        rw [hne] at h
        rw [forkTC] at h
        injection h with h1 h2
        rw [← h1]
        simp [ifuel, sfuel]
    | cons u us =>
        rw [hne] at h
        simp only [forkTC] at h
        obtain hinit | hwit := foldl_mergeTC_reject_elim
          (u :: us) noFlows s why h
        · obtain ⟨s', w', hinit⟩ := hinit
          exact absurd hinit (by simp [noFlows])
        · obtain ⟨u', hu', hJu'⟩ := hwit
          exact Nat.le_trans (ih u' s why hJu') (Nat.le_add_left _ _)
  case case32 =>
    rename_i sigs r w x rest f hdec hnone
    intro s why h
    rw [checkSeq, hdec, hnone] at h
    dsimp only at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case33 =>
    rename_i sigs r w x rest f b hdec S hsome ih
    intro s why h
    rw [checkSeq, hdec, hsome] at h
    dsimp only at h
    exact Nat.le_trans (ih s why h) (Nat.le_add_left _ _)
  case case34 =>
    rename_i sigs r w x rest dec hsome ih
    intro s why h
    rw [checkSeq, hsome] at h
    dsimp only at h
    cases hne : splitP1 x dec w with
    | nil =>
        rw [hne] at h
        rw [forkTC] at h
        injection h with h1 h2
        rw [← h1]
        simp [ifuel, sfuel]
    | cons u us =>
        rw [hne] at h
        simp only [forkTC] at h
        obtain hinit | hwit := foldl_mergeTC_reject_elim
          (u :: us) noFlows s why h
        · obtain ⟨s', w', hinit⟩ := hinit
          exact absurd hinit (by simp [noFlows])
        · obtain ⟨u', hu', hJu'⟩ := hwit
          exact Nat.le_trans (ih u' s why hJu') (Nat.le_add_left _ _)
  case case35 =>
    rename_i sigs r w x rest hdec hnone
    intro s why h
    rw [checkSeq, hdec, hnone] at h
    dsimp only at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case36 =>
    rename_i sigs r w x rest hdec hsome ih
    intro s why h
    rw [checkSeq, hdec, hsome] at h
    dsimp only at h
    exact Nat.le_trans (ih s why h) (Nat.le_add_left _ _)
  case case37 =>
    rename_i sigs r w x rest dec hsome ih
    intro s why h
    rw [checkSeq, hsome] at h
    dsimp only at h
    cases hne : splitP1 x dec w with
    | nil =>
        rw [hne] at h
        rw [forkTC] at h
        injection h with h1 h2
        rw [← h1]
        simp [ifuel, sfuel]
    | cons u us =>
        rw [hne] at h
        simp only [forkTC] at h
        obtain hinit | hwit := foldl_mergeTC_reject_elim
          (u :: us) noFlows s why h
        · obtain ⟨s', w', hinit⟩ := hinit
          exact absurd hinit (by simp [noFlows])
        · obtain ⟨u', hu', hJu'⟩ := hwit
          exact Nat.le_trans (ih u' s why hJu') (Nat.le_add_left _ _)
  case case38 =>
    rename_i sigs r w x rest hdec hnone
    intro s why h
    rw [checkSeq, hdec, hnone] at h
    dsimp only at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case39 =>
    rename_i sigs r w x rest S hlook hdec ih
    intro s why h
    rw [checkSeq, hlook, hdec] at h
    dsimp only at h
    exact Nat.le_trans (ih s why h) (Nat.le_add_left _ _)
  case case40 =>
    rename_i sigs r w x p rest ps htest hpred hnormal hthrow ih
    intro s why h
    rw [checkSeq, htest] at h
    · dsimp only at h
      cases hne : split1 x ps w with
      | nil =>
          rw [hne] at h
          rw [forkTC] at h
          injection h with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
      | cons u us =>
          rw [hne] at h
          simp only [forkTC] at h
          obtain hinit | hwit := foldl_mergeTC_reject_elim
            (u :: us) noFlows s why h
          · obtain ⟨s', w', hinit⟩ := hinit
            exact absurd hinit (by simp [noFlows])
          · obtain ⟨u', hu', hJu'⟩ := hwit
            exact Nat.le_trans (ih u' s why hJu') (Nat.le_add_left _ _)
    all_goals assumption
  case case41 =>
    rename_i sigs r w x p rest htest hlook hpred hnormal hthrow
    intro s why h
    rw [checkSeq, htest, hlook] at h
    · dsimp only at h
      injection h with h1 h2
      rw [← h1]
      simp [ifuel, sfuel]
    all_goals assumption
  case case42 =>
    rename_i sigs r w x p rest htest S hlook hpred hnormal hthrow ih
    intro s why h
    rw [checkSeq, htest, hlook] at h
    · dsimp only at h
      exact Nat.le_trans (ih s why h) (Nat.le_add_left _ _)
    all_goals assumption
  case case43 =>
    rename_i sigs r w c body rest hpop
    intro s why h
    simp only [checkSeq, hpop] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case44 =>
    rename_i sigs r w c body rest hpop hnil
    intro s why h
    simp only [checkSeq, hpop, hnil] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case45 =>
    rename_i sigs r w c body rest hpop ts σ' hσ e1 e2 e3 e4 ihr0 ihrjoin
    intro s why h
    rw [checkSeq, hpop, hσ] at h
    dsimp only at h
    exact checkRepeatTestAux_site
      (fun s' why' hR => e2 s' why' hR)
      (fun s' why' hR => e4 s' why' hR)
      (fun s' why' hR => ihrjoin s' why' hR)
      (fun s' why' hR => ihr0 s' why' hR) s why h
  case case46 =>
    rename_i sigs r w c body rest ts σ' hpop
    intro s why h
    simp only [checkSeq, hpop] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case47 =>
    rename_i sigs r w x body rest hpop
    intro s why h
    simp only [checkSeq, hpop] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case48 =>
    rename_i sigs r w x body rest hpop ts σ' hσ w₀ ih3 ih2 ih1
    intro s why h
    rw [checkSeq, hpop] at h
    dsimp only at h
    rw [hσ] at h
    dsimp only at h
    obtain hinit | hwit := foldl_mergeTC_reject_elim ts vacOk s why h
    · obtain ⟨s', w', hinit⟩ := hinit
      exact absurd hinit (by simp [vacOk])
    · obtain ⟨a, ha, hJa⟩ := hwit
      cases a with
      | isValue vv =>
          cases vv with
          | listV vs =>
              have hk : sfuel body + sfuel rest + 3
                  ≤ sfuel (Instr.kForStart x body :: rest) := by
                have hkf : ifuel (Instr.kForStart x body)
                    = sfuel body + 4 := rfl
                rw [sfuel_cons, hkf]
                omega
              exact Nat.le_trans (ih3 vs s why hJa) hk
          | undefined | null | boolean _ | number _ | str _ | obj _
          | descV _ | compl _ _ =>
              dsimp only at hJa
              injection hJa with h1 h2
              rw [← h1]
              simp [ifuel, sfuel]
      | anyValue cc =>
          cases cc with
          | list =>
              dsimp only at hJa
              obtain hl | hr := mergeTC_reject_elim hJa
              · exact Nat.le_trans (ih2 s why hl) (Nat.le_add_left _ _)
              · have hkf : ifuel (Instr.kForStart x body)
                    = sfuel body + 4 := rfl
                have hk : Nat.max (ifuel (Instr.kForStart x body))
                    (sfuel body + sfuel rest)
                    ≤ sfuel (Instr.kForStart x body :: rest) := by
                  rw [sfuel_cons, hkf]
                  exact Nat.max_le.mpr ⟨by omega, by omega⟩
                exact Nat.le_trans (ih1 s why hr) hk
          | undef | null | bool | num | str | obj _ | desc =>
              dsimp only at hJa
              injection hJa with h1 h2
              rw [← h1]
              simp [ifuel, sfuel]
      | complN _ | complT | desc _ | notPresent =>
          dsimp only at hJa
          injection hJa with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
  case case49 =>
    rename_i sigs r w x body rest hpop hnil
    intro s why h
    rw [checkSeq, hpop, hnil] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case50 =>
    rename_i sigs r w x body rest ts σ' hpop
    intro s why h
    simp only [checkSeq, hpop] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case51 =>
    rename_i sigs r w x elems body rest ih
    intro s why h
    simp only [checkSeq] at h
    have hk : ifuel (Instr.kForBody x elems body)
        = (sfuel body + 3) * (elems.length + 2) + 1 := rfl
    have hge : sfuel body + sfuel rest + 3
        ≤ ifuel (Instr.kForBody x elems body) + sfuel rest := by
      have h2 : 2 ≤ elems.length + 2 := by omega
      have hmul : (sfuel body + 3) * 2
          ≤ (sfuel body + 3) * (elems.length + 2) :=
        Nat.mul_le_mul_left _ h2
      rw [hk]
      omega
    exact Nat.le_trans (ih s why h) hge
  case case52 =>
    rename_i sigs r w rest hσ
    intro s why h
    simp only [checkSeq, hσ] at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
  case case53 =>
    rename_i sigs r w rest ts σ' hσ ih1
    intro s why h
    rw [checkSeq, hσ] at h
    dsimp only at h
    obtain hinit | hwit := foldl_mergeTC_reject_elim ts vacOk s why h
    · obtain ⟨s', w', hinit⟩ := hinit
      exact absurd hinit (by simp [vacOk])
    · obtain ⟨a, ha, hJa⟩ := hwit
      cases a with
      | isValue bv =>
          cases bv with
          | boolean b =>
              cases b with
              | true =>
                  dsimp only at hJa
                  exact Nat.le_trans (ih1 s why hJa) (Nat.le_add_left _ _)
              | false =>
                  dsimp only at hJa
                  exact Nat.le_trans (ih1 s why (markDebt_reject_passthrough hJa))
                    (Nat.le_add_left _ _)
          | undefined | null | number _ | str _ | obj _
          | listV _ | descV _ | compl _ _ =>
              dsimp only at hJa
              injection hJa with h1 h2
              rw [← h1]
              simp [ifuel, sfuel]
      | complN _ | complT | desc _ | notPresent =>
          dsimp only at hJa
          injection hJa with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
      | anyValue cc =>
          cases cc with
          | bool =>
              exact Nat.le_trans (ih1 s why (markDebt_reject_passthrough hJa))
                (Nat.le_add_left _ _)
          | undef => dsimp only at hJa; injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
          | null | num | str | list | obj _ | desc =>
              dsimp only at hJa; injection hJa with h1 h2; rw [← h1]; simp [ifuel, sfuel]
  case case54 =>
    rename_i hstep
    intro s why h
    rw [checkSeq] at h
    rw [hstep] at h
    dsimp only at h
    injection h with h1 h2
    rw [← h1]
    simp [ifuel, sfuel]
    all_goals assumption
  case case55 =>
    rename_i sigs r w i rest d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13
      d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 ws hstep ih1
    intro s why h
    rw [checkSeq, hstep] at h
    · dsimp only at h
      cases hne : ws with
      | nil =>
          rw [hne] at h
          rw [forkTC] at h
          injection h with h1 h2
          rw [← h1]
          simp [ifuel, sfuel]
      | cons u us =>
          rw [hne] at h
          simp only [forkTC] at h
          obtain hinit | hwit := foldl_mergeTC_reject_elim
            (u :: us) vacOk s why h
          · obtain ⟨s', w', hinit⟩ := hinit
            exact absurd hinit (by intro hc; exact TCResult.noConfusion hc)
          · obtain ⟨u', hu', hJu'⟩ := hwit
            exact Nat.le_trans (ih1 u' s why hJu') (Nat.le_add_left _ _)
    all_goals assumption
  case case56 =>
    rename_i sigs r w writes body rest site Γstar site' why' hbody ih2 ih1
    intro s why h
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.reject site' why' := hbody
    simp only [checkLoopFixed, hb] at h
    injection h with h1 h2
    rw [← h1]
    exact Nat.le_trans (ih1 site' why' hbody)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _))
  case case57 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks fr hrest
      ih3 ih2 ih1
    intro s why h
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    have hr : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs r
            body writes w.σ) (bigBound body) w.Γ) fb.falls writes,
          σ := w.σ } rest
        = TCResult.flows fr := hrest
    simp only [checkLoopFixed, hb, hstacks, hr] at h
    exact absurd h (by simp)
  case case58 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks hrest
      ih3 ih2 ih1
    intro s why h
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, hstacks] at h
    cases hres : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η Γstar fb.falls writes, σ := w.σ } rest with
    | flows fr => exact absurd hres (hrest fr)
    | reject s2 why2 =>
        rw [hres] at h
        injection h with h1 h2
        rw [← h1]
        exact Nat.le_trans (ih1 s2 why2 hres)
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _))
  case case59 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks ih2 ih1
    intro s why h
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    simp only [checkLoopFixed, hb, if_neg hstacks] at h
    injection h with h1 h2
    rw [← h1]
    exact Nat.le_max_left _ _
  case case60 =>
    rename_i η sigs r body writes σ Γ a hbody ih1
    exact True.intro
  case case61 =>
    rename_i η sigs r body writes σ Γ s' why' hbody ih1
    exact True.intro
  case case62 =>
    rename_i sigs r w x body rest ih
    intro s why h
    simp only [checkForList] at h
    exact Nat.le_trans (ih s why h) (by omega)
  case case63 =>
    rename_i sigs r w x body rest v0 vs' s1 w1 hblock ih
    intro s why h
    simp only [checkForList] at h
    rw [hblock] at h
    dsimp only at h
    injection h with h1 h2
    exact h1 ▸ Nat.le_trans (ih s1 w1 hblock) (by
      have h1 : ifuel (Instr.kEval (Expr.const v0)) = efuel (Expr.const v0) + 1 := rfl
      have h2 : ifuel (Instr.kSet x) = 1 := rfl
      have h3 : efuel (Expr.const v0) = 1 := by simp [efuel]
      rw [sfuel_cons, sfuel_cons, h1, h2, h3]
      omega)
  case case64 =>
    rename_i sigs r w x body rest v0 vs' fb hblock ih2 ih1
    intro s why h
    simp only [checkForList] at h
    rw [hblock] at h
    obtain hinit | hwit := foldl_mergeTC_reject_elim fb.falls noFlows s why h
    · obtain ⟨s', w', hinit⟩ := hinit
      exact absurd hinit (by intro hc; exact TCResult.noConfusion hc)
    · obtain ⟨u', hu', hJu'⟩ := hwit
      exact ih1 u' s why hJu'

set_option maxHeartbeats 4000000 in
/-- The hmsgB of checkLoopIter_reject_descend: the BODY's reject
    never carries the loop's own site — the site-provenance's ifuel
    bound (ifuel s ≤ sfuel body) contradicts the kForStart site's
    fuel (sfuel body + 4). -/
theorem checkSeq_body_notLoopSite (sigs : SigTable) (r : Ty)
    (x : «String») (body : List Instr) (w : World)
    (s : Instr) (why : «String»)
    (h : checkSeq sigs r w body = TCResult.reject s why) :
    s ≠ Instr.kForStart x body := by
  intro hs
  have hb := checkSeq_reject_site_bound sigs r w body s why h
  rw [hs] at hb
  simp only [ifuel] at hb
  omega

/-! ## THE FUEL-DOMINATION LAYER (the relaxed motive's two mixed
cases). The strict loop motive is FALSE at universal fuel (see
StrictMotiveCounterexample): the motive2 of checkSeq_specialize
must be the RELAXED specLeR (the reject escape). The two mixed
cases of the loop arms then need exactly the dominations below —
proven by fuel-induction with the join-monotonicity stack. -/

/-- envLe transfers across a lookup-congruent RIGHT environment
    (every component reads tyLookup only). -/
theorem envLe_lookupCongr {Γ1 Γ2 Γ3 : TyEnv}
    (h : ∀ (x : «String»), tyLookup Γ2 x = tyLookup Γ3 x)
    (hle : envLe Γ1 Γ2) : envLe Γ1 Γ3 := by
  obtain ⟨h1, h2, h3⟩ := hle
  refine ⟨fun x => ?_, fun x t' ht' => ?_, fun x t ht hne => ?_⟩
  · rw [← h x]; exact h1 x
  · rw [← h x]; exact h2 x t' ht'
  · rw [← h x] at ht
    exact h3 x t ht hne

/-- envCov transfers across a lookup-congruent RIGHT environment. -/
theorem envCov_lookupCongr {η : HeapCallableTy} {Γ1 Γ2 Γ3 : TyEnv}
    (h : ∀ (x : «String»), tyLookup Γ2 x = tyLookup Γ3 x)
    (hcov : envCov η Γ1 Γ2) : envCov η Γ1 Γ3 := by
  intro x t' ht'
  obtain ⟨t, ht, hty⟩ := hcov x t' ht'
  rw [h x] at ht
  exact ⟨t, ht, hty⟩

/-- worldLe transfers across a lookup-congruent RIGHT world (the
    stable join is lookup-congruent to the round world). -/
theorem worldLe_lookupCongr {w1 w2 w3 : World}
    (hΓ : ∀ (x : «String»), tyLookup w2.Γ x = tyLookup w3.Γ x)
    (hη : w2.η = w3.η) (hσ : w2.σ = w3.σ) (h : worldLe w1 w2) : worldLe w1 w3 := by
  obtain ⟨hη1, hΓl, hσle, hcovΓ, hcovσ⟩ := h
  exact ⟨hη1.trans hη, envLe_lookupCongr hΓ hΓl, by rw [← hσ]; exact hσle,
    envCov_lookupCongr hΓ hcovΓ, by rw [← hσ]; exact hcovσ⟩

/-- envLe transfers across a lookup-congruent LEFT environment. -/
theorem envLe_lookupCongr_left {Γ1' Γ1 Γ2 : TyEnv}
    (h : ∀ (x : «String»), tyLookup Γ1' x = tyLookup Γ1 x)
    (hle : envLe Γ1 Γ2) : envLe Γ1' Γ2 := by
  obtain ⟨h1, h2, h3⟩ := hle
  refine ⟨fun x => ?_, fun x t' ht' => ?_, fun x t ht hne => ?_⟩
  · rw [h x]; exact h1 x
  · rw [h x] at ht'
    exact h2 x t' ht'
  · obtain ⟨t', ht', hne', hty'⟩ := h3 x t ht hne
    refine ⟨t', ?_, hne', hty'⟩
    rw [h x]; exact ht'

/-- envCov transfers across a lookup-congruent LEFT environment. -/
theorem envCov_lookupCongr_left {η : HeapCallableTy} {Γ1' Γ1 Γ2 : TyEnv}
    (h : ∀ (x : «String»), tyLookup Γ1' x = tyLookup Γ1 x)
    (hcov : envCov η Γ1 Γ2) : envCov η Γ1' Γ2 := by
  intro x t' ht'
  rw [h x] at ht'
  exact hcov x t' ht'

/-- worldLe transfers across a lookup-congruent LEFT world (the
    congruent falls' domination from the original's). -/
theorem worldLe_lookupCongr_left {w1' w1 w3 : World}
    (hΓ : ∀ (x : «String»), tyLookup w1'.Γ x = tyLookup w1.Γ x)
    (hσ : w1'.σ = w1.σ) (hη : w1'.η = w1.η)
    (h : worldLe w1 w3) : worldLe w1' w3 := by
  obtain ⟨hη3, hΓle, hσle, hcovΓ, hcovσ⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hη.trans hη3
  · exact envLe_lookupCongr_left hΓ hΓle
  · rw [hσ]; exact hσle
  · rw [hη]; exact envCov_lookupCongr_left hΓ hcovΓ
  · rw [hη, hσ]; exact hcovσ

set_option maxHeartbeats 4000000 in
/-- THE FIRST DOMINATION (case58's instance, the fuel-induction):
    a world BELOW a stabilized round-world iterates dominated by
    the round's exit verdict. The rounds stay below the stable
    join (loopJoin_worldLe + the stable lookup-congruence), so
    the induction's invariant is preserved at every recursion;
    the stable exits dominate via the tail's covariance at the
    joined worlds; every reject escapes (specLeR). -/
theorem iter_below_exit (sigs : SigTable) (r : Ty) (writes : List «String»)
    (body rest : List Instr) (site : Instr) (w : World) (fb : Flows)
    (hbodyW : checkSeq sigs r w body = TCResult.flows fb)
    (hst : envStable (loopJoinEnv w.η w.Γ fb.falls writes) w.Γ = true)
    (hbody : ∀ (w'' : World), worldLe w'' w →
      specLe (checkSeq sigs r w'' body) (checkSeq sigs r w body))
    (hrest : ∀ (w'' : World), worldLe w''
        { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } →
      specLe (checkSeq sigs r w'' rest)
        (checkSeq sigs r { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } rest)) :
    ∀ (fuel : Nat) (w' : World), worldLe w' w →
      specLeR (checkLoopIter sigs r w' writes body rest site fuel)
        (match checkSeq sigs r
            { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } rest with
         | .flows fr => .flows
             { exits := fb.exits || fr.exits
             , throws := fb.throws || fr.throws
             , falls := fr.falls
             , assumes := fb.assumes ++ fr.assumes }
         | res => res) := by
  intro fuel
  induction fuel with
  | zero =>
      intro w' hw'
      cases ht : checkSeq sigs r
          { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } rest with
      | reject s why => rw [checkLoopIter]; exact True.intro
      | flows fr =>
          rw [checkLoopIter]
          exact Or.inl ⟨site, "loop invariant did not stabilize", rfl⟩
  | succ fuel ih =>
      intro w' hw'
      cases ht : checkSeq sigs r
          { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } rest with
      | reject s why => rw [checkLoopIter]; exact True.intro
      | flows fr =>
          cases hb'' : checkSeq sigs r w' body with
          | reject s why =>
              rw [checkLoopIter, hb'']
              exact Or.inl ⟨s, why, rfl⟩
          | flows fb'' =>
              rw [checkLoopIter, hb'']
              dsimp only
              by_cases hneu'' : worldsStacksEmpty fb''.falls = true
              · rw [if_pos hneu'']
                by_cases hst'' : envStable
                    (loopJoinEnv w'.η w'.Γ fb''.falls writes) w'.Γ = true
                · rw [if_pos hst'']
                  cases ht'' : checkSeq sigs r
                      { w' with Γ := loopJoinEnv w'.η w'.Γ fb''.falls writes } rest with
                  | reject s why => exact Or.inl ⟨s, why, rfl⟩
                  | flows fr'' =>
                      refine Or.inr ?_
                      have hfallcov : ∀ v' ∈ fb''.falls, ∃ u ∈ fb.falls,
                          envCov w.η v'.Γ u.Γ := by
                        intro v' hv'
                        have hbody' := hbody w' hw'
                        rw [hb'', hbodyW] at hbody'
                        obtain ⟨u, hu, hle⟩ := hbody' v' hv'
                        refine ⟨u, hu, ?_⟩
                        have heta' : v'.η = w'.η :=
                          checkSeq_falls_eta sigs r w' body v'
                            (by rw [hb'']; exact hv')
                        exact ((heta'.trans hw'.1) ▸ hle.2.2.2.1)
                      have hΓeq : loopJoinEnv w'.η w'.Γ fb''.falls writes
                          = loopJoinEnv w.η w'.Γ fb''.falls writes :=
                        congrArg (fun η => loopJoinEnv η w'.Γ fb''.falls writes) hw'.1
                      have hj := loopJoin_worldLe (η := w.η) (xs := writes) hw' hw'.1
                        hfallcov
                      have hrest' := hrest _ (hΓeq ▸ hj)
                      rw [ht'', ht] at hrest'
                      exact hrest'
                · rw [if_neg hst'']
                  have hfallcov : ∀ v' ∈ fb''.falls, ∃ u ∈ fb.falls,
                      envCov w.η v'.Γ u.Γ := by
                    intro v' hv'
                    have hbody' := hbody w' hw'
                    rw [hb'', hbodyW] at hbody'
                    obtain ⟨u, hu, hle⟩ := hbody' v' hv'
                    refine ⟨u, hu, ?_⟩
                    have heta' : v'.η = w'.η :=
                      checkSeq_falls_eta sigs r w' body v' (by rw [hb'']; exact hv')
                    exact ((heta'.trans hw'.1) ▸ hle.2.2.2.1)
                  have hwjj : worldLe
                      { w' with Γ := loopJoinEnv w'.η w'.Γ fb''.falls writes }
                      { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } := by
                    have hΓeq : loopJoinEnv w'.η w'.Γ fb''.falls writes
                        = loopJoinEnv w.η w'.Γ fb''.falls writes :=
                      congrArg (fun η => loopJoinEnv η w'.Γ fb''.falls writes) hw'.1
                    have hj := loopJoin_worldLe (η := w.η) (xs := writes) hw' hw'.1
                      hfallcov
                    exact hΓeq ▸ hj
                  have hih := ih _
                    (worldLe_lookupCongr
                      (w2 := { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes }) (w3 := w)
                      (fun x => envStable_lookup_eq
                        (loopJoinEnv w.η w.Γ fb.falls writes) w.Γ hst x) rfl rfl hwjj)
                  rw [ht] at hih
                  exact hih
              · rw [if_neg hneu'']
                exact Or.inl ⟨site, "loop body is not stack-neutral", rfl⟩

/-- worldCongr is symmetric. -/
theorem worldCongr_symm {w1 w2 : World} (h : worldCongr w1 w2) : worldCongr w2 w1 :=
  ⟨h.1.symm, h.2.1.symm, fun x => (h.2.2 x).symm⟩

/-- fallsCongr is symmetric. -/
theorem fallsCongr_symm : ∀ {fs1 fs2 : Worlds}, fallsCongr fs1 fs2 →
    fallsCongr fs2 fs1 := by
  intro fs1
  induction fs1 with
  | nil =>
      intro fs2 h
      cases fs2 with
      | nil => exact True.intro
      | cons u fs => exact absurd h (by simp [fallsCongr])
  | cons u fs ih =>
      intro fs2 h
      cases fs2 with
      | nil => exact absurd h (by simp [fallsCongr])
      | cons u' fs' =>
          obtain ⟨hu, hfs⟩ := h
          exact ⟨worldCongr_symm hu, ih hfs⟩

/-- envStable from the global lookup agreement (the guard
    transfer for the congruence cases). -/
theorem envStable_of_lookup_eq (Γ' Γ : TyEnv)
    (h : ∀ x, tyLookup Γ' x = tyLookup Γ x) : envStable Γ' Γ = Bool.true := by
  unfold envStable
  refine List.all_eq_true.mpr ?_
  intro p _
  obtain ⟨x', t'⟩ := p
  show (tyLookup Γ' x' == tyLookup Γ x') = true
  rw [h x']
  simp

/-- worldsStacksEmpty transfers over fallsCongr (the pointwise
    sigma-equalities). -/
theorem worldsStacksEmpty_congr : ∀ {fs1 fs2 : Worlds}, fallsCongr fs1 fs2 →
    worldsStacksEmpty fs1 = worldsStacksEmpty fs2 := by
  intro fs1
  induction fs1 with
  | nil =>
      intro fs2 h
      cases fs2 with
      | nil => rfl
      | cons u fs => exact absurd h (by simp [fallsCongr])
  | cons u fs ih =>
      intro fs2 h
      cases fs2 with
      | nil => exact absurd h (by simp [fallsCongr])
      | cons u' fs' =>
          obtain ⟨⟨hη, hσ, hΓ⟩, hfs⟩ := h
          show (u.σ.length == 0 && worldsStacksEmpty fs) =
            (u'.σ.length == 0 && worldsStacksEmpty fs')
          rw [hσ, ih hfs]

/-- The OLD join's lookup congruence (genericJoinEnv: the binding
    is the constant anyT, so the ws do not matter — only the Γ
    fallback and the xs-heads do; the same case analysis as
    worldCongr_bind). -/
theorem genericJoinEnv_congr {η : HeapCallableTy} {Γ1 Γ2 : TyEnv}
    {ws1 ws2 : Worlds} {xs : List «String»}
    (hΓ : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x) :
    ∀ (x : «String»), tyLookup (genericJoinEnv η Γ1 ws1 xs) x
      = tyLookup (genericJoinEnv η Γ2 ws2 xs) x := by
  intro x
  unfold genericJoinEnv genericJoinBinding
  rw [tyLookup_append, tyLookup_append]
  cases hl : tyLookup (xs.map fun y => (y, anyT)) x with
  | none => exact hΓ x
  | some t => rfl

/-- envGenericStable transfers over lookup agreement (the binding
    is the constant anyT; the comparison reads the Γ through
    lookupTyOrAbsent). -/
theorem envGenericStable_congr {η : HeapCallableTy} {Γ1 Γ2 : TyEnv}
    {ws1 ws2 : Worlds} {xs : List «String»}
    (hΓ : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x) :
    envGenericStable η Γ1 ws1 xs = envGenericStable η Γ2 ws2 xs := by
  unfold envGenericStable genericJoinBinding
  have hfun : (fun x => (anyT == lookupTyOrAbsent Γ1 x)) =
      (fun x => (anyT == lookupTyOrAbsent Γ2 x)) := by
    funext x
    rw [lookupTyOrAbsent, lookupTyOrAbsent, hΓ x]
  rw [hfun]

theorem checkRepeatWhileCore_resCongr {sigs : SigTable} {r : Ty}
    {w1 w2 : World} {c : Expr} {body rest : List Instr}
    {entryTy1 entryTy2 : Option Ty}
    {be1 be2 bi1 bi2 : TCResult}
    {te1 te2 : Unit → TCResult} {ti1 ti2 : Unit → TCResult}
    (hc : worldCongr w1 w2)
    (het : entryTy1 = entryTy2)
    (hbe : resCongr be1 be2)
    (hbi : resCongr bi1 bi2)
    (hti : resCongr (ti1 ()) (ti2 ())) :
    resCongr (checkRepeatWhileCore sigs r w1 c body rest entryTy1
        be1 bi1 te1 ti1)
      (checkRepeatWhileCore sigs r w2 c body rest entryTy2
        be2 bi2 te2 ti2) := by
  unfold checkRepeatWhileCore
  rw [hc.2.1]
  cases hσ : w2.σ with
  | nil =>
      rw [het]
      cases het2 : entryTy2 with
      | none => exact True.intro
      | some t =>
          try dsimp only
          cases htm : tmoves t [.anyValue .bool] with
          | false => exact True.intro
          | true =>
              try dsimp only
              cases hbeq : be1 with
              | reject s why =>
                  cases hbe2 : be2 with
                  | reject s2 why2 => exact True.intro
                  | flows f2 =>
                      rw [hbeq, hbe2] at hbe
                      exact (hbe : False).elim
              | flows fb1 =>
                  cases hbe2 : be2 with
                  | reject s2 why2 =>
                      rw [hbeq, hbe2] at hbe
                      exact (hbe : False).elim
                  | flows fb2 =>
                      rw [hbeq, hbe2] at hbe
                      have hfs : fallsCongr fb1.falls fb2.falls := hbe
                      try dsimp only
                      have hneuEq : worldsStacksEmpty fb2.falls
                          = worldsStacksEmpty fb1.falls :=
                        (worldsStacksEmpty_congr hfs).symm
                      rw [hneuEq]
                      cases hneu : worldsStacksEmpty fb1.falls with
                      | false => exact True.intro
                      | true =>
                          try dsimp only
                          have hη2 : w2.η = w1.η := hc.1.symm
                          rw [hη2]
                          have hJΓ : ∀ x, tyLookup
                              (genericJoinEnv w1.η w1.Γ fb1.falls (instrsWrites body)) x
                              = tyLookup
                                (genericJoinEnv w1.η w2.Γ fb2.falls (instrsWrites body)) x :=
                            genericJoinEnv_congr (Γ1 := w1.Γ) (Γ2 := w2.Γ)
                              (ws1 := fb1.falls) (ws2 := fb2.falls) (xs := instrsWrites body)
                              hc.2.2
                          have htyEq : typeOfE sigs
                              (genericJoinEnv w1.η w1.Γ fb1.falls (instrsWrites body)) c
                              = typeOfE sigs
                                (genericJoinEnv w1.η w2.Γ fb2.falls (instrsWrites body)) c :=
                            typeOfE_congr sigs hJΓ c
                          rw [htyEq]
                          cases hty : typeOfE sigs
                              (genericJoinEnv w1.η w2.Γ fb2.falls (instrsWrites body)) c with
                          | none => exact True.intro
                          | some tj =>
                              try dsimp only
                              cases htm2 : tmoves tj [.anyValue .bool] with
                              | false => exact True.intro
                              | true =>
                                  try dsimp only
                                  cases hbieq : bi1 with
                                  | reject s why =>
                                      cases hbi2 : bi2 with
                                      | reject s2 why2 => exact True.intro
                                      | flows f2 =>
                                          rw [hbieq, hbi2] at hbi
                                          exact (hbi : False).elim
                                  | flows fj1 =>
                                      cases hbi2 : bi2 with
                                      | reject s2 why2 =>
                                          rw [hbieq, hbi2] at hbi
                                          exact (hbi : False).elim
                                      | flows fj2 =>
                                          rw [hbieq, hbi2] at hbi
                                          have hfjs : fallsCongr fj1.falls fj2.falls := hbi
                                          try dsimp only
                                          have hcond :
                                              (worldsStacksEmpty fj2.falls &&
                                                envGenericStable w1.η
                                                  (genericJoinEnv w1.η w2.Γ fb2.falls
                                                    (instrsWrites body)) fj2.falls
                                                  (instrsWrites body))
                                              = (worldsStacksEmpty fj1.falls &&
                                                envGenericStable w1.η
                                                  (genericJoinEnv w1.η w1.Γ fb1.falls
                                                    (instrsWrites body)) fj1.falls
                                                  (instrsWrites body)) := by
                                            have hsw : worldsStacksEmpty fj2.falls
                                              = worldsStacksEmpty fj1.falls :=
                                              worldsStacksEmpty_congr (fallsCongr_symm hfjs)
                                            rw [hsw]
                                            rw [envGenericStable_congr
                                              (Γ1 := genericJoinEnv w1.η w1.Γ fb1.falls
                                                (instrsWrites body))
                                              (Γ2 := genericJoinEnv w1.η w2.Γ fb2.falls
                                                (instrsWrites body))
                                              (ws1 := fj1.falls) (ws2 := fj2.falls)
                                              (xs := instrsWrites body) hJΓ]
                                          rw [hcond]
                                          cases hgc : worldsStacksEmpty fj1.falls &&
                                              envGenericStable w1.η
                                                (genericJoinEnv w1.η w1.Γ fb1.falls
                                                  (instrsWrites body)) fj1.falls
                                              (instrsWrites body) with
                                          | false => exact True.intro
                                          | true =>
                                              try dsimp only
                                              cases hbot : boolOnlyTrue tj with
                                              | true => exact True.intro
                                              | false =>
                                                  cases hfr1 : ti1 () with
                                                  | reject s2 why2 =>
                                                      cases hfr2 : ti2 () with
                                                      | reject s3 why3 => exact True.intro
                                                      | flows fr2 =>
                                                          rw [hfr1, hfr2] at hti
                                                          exact (hti : False).elim
                                                  | flows fr1 =>
                                                      cases hfr2 : ti2 () with
                                                      | reject s3 why3 =>
                                                          rw [hfr1, hfr2] at hti
                                                          exact (hti : False).elim
                                                      | flows fr2 =>
                                                          rw [hfr1, hfr2] at hti
                                                          exact hti
  | cons t σ' => exact True.intro

/-- boolBranchTC's congruence: the per-atom dispatch (the boolean
    atoms merge; the others reject identically). -/
theorem boolBranchTC_resCongr {site : Instr} {ts : Ty}
    {tr1 tr2 fr1 fr2 : TCResult}
    (htr : resCongr tr1 tr2) (hfr : resCongr fr1 fr2) :
    resCongr (boolBranchTC site ts tr1 fr1) (boolBranchTC site ts tr2 fr2) := by
  have key : ∀ (l : Ty), ∀ (acc1 acc2 : TCResult), resCongr acc1 acc2 →
      resCongr
        (l.foldl (fun acc a => mergeTC acc
          (match a with
           | .isValue (.boolean Bool.true) => tr1
           | .isValue (.boolean Bool.false) => fr1
           | .anyValue .bool => mergeTC tr1 fr1
           | _ => .reject site "loop verdict is not boolean")) acc1)
        (l.foldl (fun acc a => mergeTC acc
          (match a with
           | .isValue (.boolean Bool.true) => tr2
           | .isValue (.boolean Bool.false) => fr2
           | .anyValue .bool => mergeTC tr2 fr2
           | _ => .reject site "loop verdict is not boolean")) acc2) := by
    intro l
    induction l with
    | nil => intro acc1 acc2 hacc; exact hacc
    | cons a l ih =>
        intro acc1 acc2 hacc
        refine ih _ _ (mergeTC_resCongr hacc ?_)
        cases a with
        | isValue vv =>
            cases vv with
            | boolean b =>
                cases b with
                | true => exact htr
                | false => exact hfr
            | undefined | null | number _ | str _ | obj _
            | descV _ | compl _ _ | listV _ => exact True.intro
        | anyValue cc =>
            cases cc with
            | bool => exact mergeTC_resCongr htr hfr
            | undef | null | num | str | list | obj _ | desc => exact True.intro
        | complN _ | complT | desc _ | notPresent => exact True.intro
  exact key ts vacOk vacOk True.intro

/-- checkRepeatWhileAux's congruence. -/
theorem checkRepeatWhileAux_resCongr {sigs : SigTable} {r : Ty}
    {w1 w2 : World} {c : Expr} {body rest : List Instr}
    {entryTy1 entryTy2 : Option Ty}
    {be1 be2 bi1 bi2 : TCResult}
    {te1 te2 ti1 ti2 : Unit → TCResult}
    (hc : worldCongr w1 w2) (het : entryTy1 = entryTy2)
    (hbe : resCongr be1 be2) (hbi : resCongr bi1 bi2)
    (hti : resCongr (ti1 ()) (ti2 ()))
    (hte : resCongr (te1 ()) (te2 ())) :
    resCongr (checkRepeatWhileAux sigs r w1 c body rest entryTy1 be1 bi1 te1 ti1)
      (checkRepeatWhileAux sigs r w2 c body rest entryTy2 be2 bi2 te2 ti2) := by
  unfold checkRepeatWhileAux
  rw [het, hc.2.1]
  cases hσ : w2.σ with
  | nil =>
      cases het2 : entryTy2 with
      | none => exact True.intro
      | some t =>
          try dsimp only
          have hη2 : w2.η = w1.η := hc.1.symm
          rw [hη2]
          cases htm : tmoves (normalizeTy w1.η t) [.anyValue .bool] with
          | false => exact True.intro
          | true =>
              try dsimp only
              exact boolBranchTC_resCongr
                (checkRepeatWhileCore_resCongr hc rfl hbe hbi hti)
                hte
  | cons t σ' => exact True.intro

/-- checkRepeatTestAux's congruence. -/
theorem checkRepeatTestAux_resCongr {sigs : SigTable} {r : Ty}
    {w1 w2 : World} {c : Expr} {body rest : List Instr} {ts : Ty}
    {be1 be2 bi1 bi2 : TCResult}
    {te1 te2 ti1 ti2 : Unit → TCResult}
    (hc : worldCongr w1 w2)
    (hbe : resCongr be1 be2) (hbi : resCongr bi1 bi2)
    (hti : resCongr (ti1 ()) (ti2 ()))
    (hte : resCongr (te1 ()) (te2 ())) :
    resCongr (checkRepeatTestAux sigs r w1 c body rest ts be1 bi1 te1 ti1)
      (checkRepeatTestAux sigs r w2 c body rest ts be2 bi2 te2 ti2) := by
  unfold checkRepeatTestAux
  have hη2 : w2.η = w1.η := hc.1.symm
  rw [hη2]
  have htyEq : typeOfE sigs w1.Γ c = typeOfE sigs w2.Γ c :=
    typeOfE_congr sigs hc.2.2 c
  rw [htyEq]
  cases hty : typeOfE sigs w2.Γ c with
  | none =>
      exact boolBranchTC_resCongr
        (checkRepeatWhileCore_resCongr hc rfl hbe hbi hti) hte
  | some t =>
      exact boolBranchTC_resCongr
        (checkRepeatWhileCore_resCongr hc rfl hbe hbi hti) hte

/-- The falls-varying join congruence (the SR-native form, on the
    checker's inline join bodies): lookup-agreeing envs and
    pointwise-congruent falls give lookup-agreeing joins. This is
    what the loop-congruence cases need (the two sides' body-falls
    differ). The filterMap-matching elaboration needs a dedicated
    pass — the LoopFuel-native version (on the factored
    joinBinding) is PROVEN; this form is the named obligation. -/
theorem loopJoinEnv_congr_falls {η : HeapCallableTy} {Γ1 Γ2 : TyEnv}
    {fs1 fs2 : Worlds} {xs : List «String»}
    (hΓ : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x)
    (hfs : fallsCongr fs1 fs2) :
    ∀ (x : «String»), tyLookup (loopJoinEnv η Γ1 fs1 xs) x
      = tyLookup (loopJoinEnv η Γ2 fs2 xs) x := by
  have hcoll : ∀ (y : «String»), (List.flatMap (fun u =>
      match tyLookup u.Γ y with
      | some t => [t]
      | none => []) fs1) =
    (List.flatMap (fun u =>
      match tyLookup u.Γ y with
      | some t => [t]
      | none => []) fs2) :=
    fun y => fallsCongr_collects hfs y
  intro x
  unfold loopJoinEnv
  induction xs with
  | nil => simp only; exact hΓ x
  | cons y ys ih =>
      have hbind : (VTy.notPresent :: (tyLookup Γ1 y).getD [] ++
          generalizeTy η ((List.flatMap (fun u =>
            match tyLookup u.Γ y with
            | some t => [t]
            | none => []) fs1).flatten)) =
        (VTy.notPresent :: (tyLookup Γ2 y).getD [] ++
          generalizeTy η ((List.flatMap (fun u =>
            match tyLookup u.Γ y with
            | some t => [t]
            | none => []) fs2).flatten)) := by
        rw [hΓ y, hcoll y]
      simp only [List.filterMap, List.cons_append]
      show tyLookup ((y, eraseDups (VTy.notPresent :: (tyLookup Γ1 y).getD [] ++
            generalizeTy η ((List.flatMap (fun u =>
              match tyLookup u.Γ y with
              | some t => [t]
              | none => []) fs1).flatten)))
            :: (ys.filterMap (fun y =>
                some (y, eraseDups (VTy.notPresent :: (tyLookup Γ1 y).getD [] ++
                  generalizeTy η ((List.flatMap (fun u =>
                    match tyLookup u.Γ y with
                    | some t => [t]
                    | none => []) fs1).flatten))))) ++ Γ1) x
          = tyLookup ((y, eraseDups (VTy.notPresent :: (tyLookup Γ2 y).getD [] ++
            generalizeTy η ((List.flatMap (fun u =>
              match tyLookup u.Γ y with
              | some t => [t]
              | none => []) fs2).flatten)))
            :: (ys.filterMap (fun y =>
                some (y, eraseDups (VTy.notPresent :: (tyLookup Γ2 y).getD [] ++
                  generalizeTy η ((List.flatMap (fun u =>
                    match tyLookup u.Γ y with
                    | some t => [t]
                    | none => []) fs2).flatten))))) ++ Γ2) x
      rw [hbind]
      show (if y == x then some _ else tyLookup (_ ++ Γ1) x)
         = (if y == x then some _ else tyLookup (_ ++ Γ2) x)
      cases hyx : y == x with
      | true => rfl
      | false => exact ih

/-- The join worlds are congruent: same eta/sigma, the joins
    lookup-agree (the falls-varying join congruence). -/
theorem worldCongr_join {w1 w2 : World} {fs1 fs2 : Worlds}
    {writes : List «String»} (hc : worldCongr w1 w2)
    (hfs : fallsCongr fs1 fs2) :
    worldCongr { w1 with Γ := loopJoinEnv w1.η w1.Γ fs1 writes }
              { w2 with Γ := loopJoinEnv w2.η w2.Γ fs2 writes } := by
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro x
  rw [← hc.1]
  exact loopJoinEnv_congr_falls (fun x' => hc.2.2 x') hfs x

set_option maxHeartbeats 4000000 in
/- ## THE ROUND'S CONGRUENCE (the round-level lemma). -/

/-- THE ROUND'S CONGRUENCE: extensionally equal inputs (the
    lookup-equality) plus the body's congruence at the pair
    give extensionally equal rounds. The body-level hypothesis
    is the irreducible input; the four branch-splits:
    flows/flows via the join's congruence
    (loopJoinEnv_congr_falls + the fallsCongr from the body's
    congruence), reject/reject is the input itself (both rounds
    are the identity), and the mixed cases are contradictory
    (resCongr (flows) (reject) = False). -/
theorem joinRound_lookup_congr {η : HeapCallableTy} {sigs : SigTable}
    {r : Ty} {body : List Instr} {writes : List «String»} {σ : List Ty}
    {Γ1 Γ2 : TyEnv}
    (hlk : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x)
    (hbody : resCongr (checkSeq sigs r { η := η, Γ := Γ1, σ := σ } body)
                      (checkSeq sigs r { η := η, Γ := Γ2, σ := σ } body)) :
    ∀ x, tyLookup (joinRound η sigs r body writes σ Γ1) x
        = tyLookup (joinRound η sigs r body writes σ Γ2) x := by
  intro x
  unfold joinRound
  split
  · next fb1 hfb1 =>
      split
      · next fb2 hfb2 =>
          have h2 := hbody
          rw [hfb1, hfb2] at h2
          exact loopJoinEnv_congr_falls hlk h2 x
      · next hfb2 =>
          have h2 := hbody
          rw [hfb1, hfb2] at h2
          exact False.elim h2
  · next s1 why1 hfb1 =>
      split
      · next fb2 hfb2 =>
          have h2 := hbody
          rw [hfb1, hfb2] at h2
          exact False.elim h2
      · next hfb2 => exact hlk x


/-- THE checkSeq congruence: at worldCongruent worlds, the verdicts
    agree and the falls are pointwise congruent. This is the
    closedness/domination route's core (the fuel dominations' same-
    shape worlds) and the relational strengthening of the eta layer. -/
theorem checkSeq_resCongr (sigs : SigTable) (r : Ty) (w1 : World) (seq : List Instr) :
    ∀ (w2 : World), worldCongr w1 w2 →
      resCongr (checkSeq sigs r w1 seq) (checkSeq sigs r w2 seq) := by
  induction sigs, r, w1, seq using checkSeq.induct
  case motive2 => rename_i sigs r w1 writes body rest site; exact (∀ (w2 : World), worldCongr w1 w2 → resCongr (checkLoopFixed sigs r w1 writes body rest site) (checkLoopFixed sigs r w2 writes body rest site) : Prop)
  case motive3 => rename_i η sigs r body writes σ Γ; exact
    (∀ (Γ2 : TyEnv), (∀ x, tyLookup Γ x = tyLookup Γ2 x) →
      ∀ x, tyLookup (joinRound η sigs r body writes σ Γ) x
          = tyLookup (joinRound η sigs r body writes σ Γ2) x : Prop)
  case motive4 => rename_i sigs r w1 x body rest elems; exact (∀ (w2 : World), worldCongr w1 w2 → resCongr (checkForList sigs r w1 x body rest elems) (checkForList sigs r w2 x body rest elems) : Prop)
  case case1 =>
    rename_i sigs r w
    intro w2 hc
    simp only [checkSeq, fallsCongr]
    exact ⟨hc, True.intro⟩
  case case2 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro w2 hc
    have hσ2 : w2.σ = ts :: σ' := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, htm]
    exact True.intro
  case case3 =>
    rename_i sigs r w tail ts σ' hσ htm
    intro w2 hc
    have hσ2 : w2.σ = ts :: σ' := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, htm]
    exact True.intro
  case case4 =>
    rename_i sigs r w tail hσ
    intro w2 hc
    have hσ2 : w2.σ = [] := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, resCongr]
  case case5 =>
    rename_i sigs r w t e rest hσ
    intro w2 hc
    have hσ2 : w2.σ = [] := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, resCongr]
  case case6 =>
    rename_i sigs r w t e rest ts σ' hσ ih2 ih1
    intro w2 hc
    have hσ2 : w2.σ = ts :: σ' := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, resCongr]
    refine foldl_mergeTC_resCongr ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w with σ := σ' } (t ++ rest)
        | .isValue (.boolean Bool.false) =>
            checkSeq sigs r { w with σ := σ' } (e ++ rest)
        | .anyValue .bool =>
            mergeTC (checkSeq sigs r { w with σ := σ' } (t ++ rest))
              (checkSeq sigs r { w with σ := σ' } (e ++ rest))
        | _ => .reject (.kIte t e) "kIte: verdict is not boolean")
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w2 with σ := σ' } (t ++ rest)
        | .isValue (.boolean Bool.false) =>
            checkSeq sigs r { w2 with σ := σ' } (e ++ rest)
        | .anyValue .bool =>
            mergeTC (checkSeq sigs r { w2 with σ := σ' } (t ++ rest))
              (checkSeq sigs r { w2 with σ := σ' } (e ++ rest))
        | _ => .reject (.kIte t e) "kIte: verdict is not boolean") vacOk ?_
    intro a ha
    cases a with
    | isValue bv =>
        cases bv with
        | boolean b =>
            cases b with
            | true => exact ih2 _ (worldCongr_sigma_update hc σ')
            | false => exact ih1 _ (worldCongr_sigma_update hc σ')
        | undefined | null | listV _ | number _ | str _ | obj _
        | descV _ | compl _ _ => exact True.intro
    | anyValue c =>
        cases c with
        | bool =>
            exact mergeTC_resCongr (ih2 _ (worldCongr_sigma_update hc σ'))
              (ih1 _ (worldCongr_sigma_update hc σ'))
        | _ => exact True.intro
    | complN _ | complT | desc _ | notPresent => exact True.intro
  case case7 =>
    rename_i sigs r w x rest hnone ih
    intro w2 hc
    have hnone2 : tyLookup w2.Γ x = none := hc.2.2 x ▸ hnone
    simp only [checkSeq, hnone, hnone2, resCongr]
    exact ih _ (worldCongr_push hc _)
  case case8 =>
    rename_i sigs r w x rest S hsome ih
    intro w2 hc
    have hsome2 : tyLookup w2.Γ x = some S := hc.2.2 x ▸ hsome
    simp only [checkSeq, hsome, hsome2, resCongr]
    exact forkTC_congr (split1_congr hc) (fun {u1 u2} hu => ih u1 u2 hu)
  case case9 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case10 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case11 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case12 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case13 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case14 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case15 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case16 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case17 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case18 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case19 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case20 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case21 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case22 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case23 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case24 =>
    rename_i ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case25 =>
    rename_i hguard ih
    intro w2 hc
    rw [checkSeq, checkSeq, if_pos hguard, if_pos hguard]
    exact ih w2 hc
  case case26 =>
    rename_i hguard hnone
    intro w2 hc
    have hnone2 := typeOfE_congr _ (fun x => hc.2.2 x) _ ▸ hnone
    simp only [checkSeq, if_neg hguard, hnone, hnone2, resCongr]
  case case27 =>
    rename_i sigs r w b f x rest hnot S hsome ih
    intro w2 hc
    have hsome2 := typeOfE_congr _ (fun x => hc.2.2 x) _ ▸ hsome
    simp only [checkSeq, if_neg hnot, hsome, hsome2, resCongr]
    exact markThrow_resCongr (ih _ (worldCongr_push_eta hc (by rw [hc.1])))
  case case28 =>
    rename_i sigs r w c body rest ih4 ih3 ih2 ih1
    intro w2 hc
    have het : typeOfE sigs w.Γ c = typeOfE sigs w2.Γ c :=
      typeOfE_congr sigs (fun x => hc.2.2 x) c
    have hbe := ih4 w2 hc
    have hJΓ : ∀ x, tyLookup
        (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r w body with
           | TCResult.flows fb => fb.falls
           | TCResult.reject site why => []) (instrsWrites body)) x
        = tyLookup
          (genericJoinEnv w2.η w2.Γ
            (match checkSeq sigs r w2 body with
             | TCResult.flows fb => fb.falls
             | TCResult.reject site why => []) (instrsWrites body)) x :=
      genericJoinEnv_congr (Γ1 := w.Γ) (Γ2 := w2.Γ)
        (ws1 := match checkSeq sigs r w body with
          | TCResult.flows fb => fb.falls
          | TCResult.reject site why => [])
        (ws2 := match checkSeq sigs r w2 body with
          | TCResult.flows fb => fb.falls
          | TCResult.reject site why => [])
        (xs := instrsWrites body) (fun x => hc.2.2 x)
    have hJ : worldCongr
        { η := w.η,
          Γ :=
            genericJoinEnv w.η w.Γ
              (match checkSeq sigs r w body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := w.σ }
        { η := w2.η,
          Γ :=
            genericJoinEnv w2.η w2.Γ
              (match checkSeq sigs r w2 body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := w2.σ } :=
      ⟨hc.1, hc.2.1, hJΓ⟩
    simp only [checkSeq]
    refine markThrow_resCongr (checkRepeatWhileAux_resCongr hc het hbe
      (ih3
        { η := w2.η,
          Γ :=
            genericJoinEnv w2.η w2.Γ
              (match checkSeq sigs r w2 body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := w2.σ }
        hJ)
      (ih1
        { η := w2.η,
          Γ :=
            genericJoinEnv w2.η w2.Γ
              (match checkSeq sigs r w2 body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := w2.σ }
        hJ)
      (ih2 w2 hc))
  case case29 =>
    rename_i hnone
    intro w2 hc
    have hnone2 := typeOfE_congr _ (fun x => hc.2.2 x) _ ▸ hnone
    simp only [checkSeq, hnone, hnone2, resCongr]
  case case30 =>
    rename_i sigs r w rest hsome ih
    intro w2 hc
    have hsome2 := typeOfE_congr _ (fun x => hc.2.2 x) _ ▸ hsome
    simp only [checkSeq, hsome, hsome2, resCongr]
    exact markThrow_resCongr (ih _ (worldCongr_push_eta hc (by rw [hc.1])))
  case case31 =>
    rename_i sigs r w x rest f b dec hsome ih
    intro w2 hc
    have hsome2 : predDecide w2.η f = some dec := hc.1 ▸ hsome
    simp only [checkSeq, hsome, hsome2, resCongr]
    exact forkTC_congr (splitP1Und_congr hc) (fun {u1 u2} hu => ih u1 u2 hu)
  case case32 =>
    rename_i sigs r w x rest f b hdec hnone
    intro w2 hc
    have hnone2 : tyLookup w2.Γ x = none := hc.2.2 x ▸ hnone
    have hdec2 : predDecide w2.η f = none := hc.1 ▸ hdec
    simp only [checkSeq, hdec, hdec2, hnone, hnone2, resCongr]
  case case33 =>
    rename_i x rest f b hdec S hsome ih
    intro w2 hc
    have hsome2 : tyLookup w2.Γ x = some S := hc.2.2 x ▸ hsome
    have hdec2 : predDecide w2.η f = none := hc.1 ▸ hdec
    simp only [checkSeq, hdec, hdec2, hsome, hsome2, resCongr]
    exact ih _ (worldCongr_push hc _)
  case case34 =>
    rename_i sigs r w x rest dec hsome ih
    intro w2 hc
    simp only [checkSeq, hsome, resCongr]
    exact forkTC_congr (splitP1_congr hc) (fun {u1 u2} hu => ih u1 u2 hu)
  case case35 =>
    rename_i sigs r w x rest hdec hnone
    intro w2 hc
    have hdec2 : tyLookup w2.Γ x = none := hc.2.2 x ▸ hdec
    simp only [checkSeq, hdec, hdec2, hnone, resCongr]
  case case36 =>
    rename_i sigs r w x rest S hlook hdec ih
    intro w2 hc
    have hlook2 : tyLookup w2.Γ x = some S := hc.2.2 x ▸ hlook
    simp only [checkSeq, hdec, hlook, hlook2, resCongr]
    exact ih _ (worldCongr_push hc _)
  case case37 =>
    rename_i sigs r w x rest dec hsome ih
    intro w2 hc
    simp only [checkSeq, hsome, resCongr]
    exact forkTC_congr (splitP1_congr hc) (fun {u1 u2} hu => ih u1 u2 hu)
  case case38 =>
    rename_i sigs r w x rest hdec hnone
    intro w2 hc
    have hdec2 : tyLookup w2.Γ x = none := hc.2.2 x ▸ hdec
    simp only [checkSeq, hdec, hdec2, hnone, resCongr]
  case case39 =>
    rename_i sigs r w x rest S hlook hdec ih
    intro w2 hc
    have hlook2 : tyLookup w2.Γ x = some S := hc.2.2 x ▸ hlook
    simp only [checkSeq, hdec, hlook, hlook2, resCongr]
    exact ih _ (worldCongr_push hc _)
  case case40 =>
    rename_i sigs r w x p rest ps htest hpred hnormal hthrow ih
    intro w2 hc
    simp only [checkSeq, htest, resCongr]
    exact forkTC_congr (split1_congr hc) (fun {u1 u2} hu => ih u1 u2 hu)
  case case41 =>
    rename_i sigs r w x p rest htest hlook hpred hnormal hthrow
    intro w2 hc
    have hlook2 : tyLookup w2.Γ x = none := hc.2.2 x ▸ hlook
    simp only [checkSeq, htest, hlook, hlook2, resCongr]
  case case42 =>
    rename_i sigs r w x p rest htest S hlook hpred hnormal hthrow ih
    intro w2 hc
    have hlook2 : tyLookup w2.Γ x = some S := hc.2.2 x ▸ hlook
    simp only [checkSeq, htest, hlook, hlook2, resCongr]
    exact ih _ (worldCongr_push hc _)
  case case43 =>
    rename_i sigs r w c body rest hpop
    intro w2 hc
    have hpop2 : popTy [VTy.anyValue Ctor.bool] w2.σ = none := hc.2.1 ▸ hpop
    simp only [checkSeq, hpop, hpop2, resCongr]
  case case44 =>
    rename_i sigs r w c body rest hpop hnil
    intro w2 hc
    have hpop2 : popTy [VTy.anyValue Ctor.bool] w2.σ = some [] := hc.2.1 ▸ hpop
    have hnil2 : w2.σ = [] := hc.2.1 ▸ hnil
    simp only [checkSeq, hpop, hpop2, hnil, hnil2, resCongr]
    exact True.intro
  case case45 =>
    rename_i sigs r w c body rest hpop ts σ' hσ w₀ ih5 ih4 ih3 ih2 ih1
    intro w2 hc
    have hσ2 : w2.σ = ts :: σ' := hc.2.1 ▸ hσ
    have hpop' : popTy [.anyValue .bool] (ts :: σ') = some [] := hσ ▸ hpop
    have hc0 : worldCongr
        { η := w.η, Γ := w.Γ, σ := σ' }
        { η := w2.η, Γ := w2.Γ, σ := σ' } :=
      ⟨hc.1, rfl, hc.2.2⟩
    have hJΓ : ∀ x, tyLookup
        (genericJoinEnv w₀.η w₀.Γ
          (match checkSeq sigs r w₀ body with
          | TCResult.flows fb => fb.falls
          | TCResult.reject site why => []) (instrsWrites body)) x
        = tyLookup
          (genericJoinEnv w2.η w2.Γ
            (match checkSeq sigs r { η := w2.η, Γ := w2.Γ, σ := σ' } body with
            | TCResult.flows fb => fb.falls
            | TCResult.reject site why => []) (instrsWrites body)) x :=
      genericJoinEnv_congr (Γ1 := w₀.Γ) (Γ2 := w2.Γ)
        (ws1 := match checkSeq sigs r w₀ body with
          | TCResult.flows fb => fb.falls
          | TCResult.reject site why => [])
        (ws2 := match checkSeq sigs r { η := w2.η, Γ := w2.Γ, σ := σ' } body with
          | TCResult.flows fb => fb.falls
          | TCResult.reject site why => [])
        (xs := instrsWrites body) (fun x => hc.2.2 x)
    have hJ : worldCongr
        { η := w₀.η,
          Γ :=
            genericJoinEnv w₀.η w₀.Γ
              (match checkSeq sigs r w₀ body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := w₀.σ }
        { η := w2.η,
          Γ :=
            genericJoinEnv w2.η w2.Γ
              (match checkSeq sigs r { η := w2.η, Γ := w2.Γ, σ := σ' } body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := σ' } :=
      ⟨hc.1, rfl, hJΓ⟩
    simp only [checkSeq, hσ, hσ2, hpop']
    refine checkRepeatTestAux_resCongr hc0 ?_ ?_ ?_ ?_
    · exact ih5
        { η := w2.η, Γ := w2.Γ, σ := σ' }
        hc0
    · exact ih3
        { η := w2.η,
          Γ :=
            genericJoinEnv w2.η w2.Γ
              (match checkSeq sigs r { η := w2.η, Γ := w2.Γ, σ := σ' } body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := σ' }
        hJ
    · exact ih1
        { η := w2.η,
          Γ :=
            genericJoinEnv w2.η w2.Γ
              (match checkSeq sigs r { η := w2.η, Γ := w2.Γ, σ := σ' } body with
              | TCResult.flows fb => fb.falls
              | TCResult.reject site why => [])
              (instrsWrites body),
          σ := σ' }
        hJ
    · exact ih2
        { η := w2.η, Γ := w2.Γ, σ := σ' }
        hc0
  case case46 =>
    rename_i sigs r w c body rest hpop
    intro w2 hc
    have hpop2 := hc.2.1 ▸ hpop
    simp only [checkSeq, hpop, hpop2, resCongr]
  case case47 =>
    rename_i sigs r w x body rest hpop
    intro w2 hc
    have hpop2 : popA (.anyValue Ctor.list) w2.σ = none := hc.2.1 ▸ hpop
    simp only [checkSeq, hpop, hpop2, resCongr]
  case case48 =>
    rename_i sigs r w x body rest hpop ts σ' hσ w₀ ih3 ih2 ih1
    intro w2 hc
    have hσ2 : w2.σ = ts :: σ' := hc.2.1 ▸ hσ
    have hpop' : popA (VTy.anyValue Ctor.list) (ts :: σ') = some [] := hσ ▸ hpop
    simp only [checkSeq, hpop', hσ, hσ2, resCongr]
    refine foldl_mergeTC_resCongr ts
      (fun a =>
        match a with
        | .isValue (.listV vs) =>
            checkForList sigs r { w with σ := [] } x body rest vs
        | .anyValue .list =>
            mergeTC (checkSeq sigs r { w with σ := [] } rest)
              (checkLoopFixed sigs r { w with σ := [], Γ := (x, anyT) :: w.Γ }
                (x :: instrsWrites body) body rest (.kForStart x body))
        | _ => .reject (.kForStart x body) "for-each over a non-list")
      (fun a =>
        match a with
        | .isValue (.listV vs) =>
            checkForList sigs r { w2 with σ := [] } x body rest vs
        | .anyValue .list =>
            mergeTC (checkSeq sigs r { w2 with σ := [] } rest)
              (checkLoopFixed sigs r { w2 with σ := [], Γ := (x, anyT) :: w2.Γ }
                (x :: instrsWrites body) body rest (.kForStart x body))
        | _ => .reject (.kForStart x body) "for-each over a non-list") vacOk ?_
    intro a ha
    cases a with
    | isValue bv =>
        cases bv with
        | listV vs => exact ih3 _ _ (worldCongr_sigma_update hc [])
        | undefined | null | boolean _ | number _ | str _ | obj _
        | descV _ | compl _ _ => exact True.intro
    | anyValue c =>
        cases c with
        | list =>
            exact mergeTC_resCongr (ih2 _ (worldCongr_sigma_update hc []))
              (ih1 _ (worldCongr_bind x anyT (worldCongr_sigma_update hc [])))
        | _ => exact True.intro
    | complN _ | complT | desc _ | notPresent => exact True.intro
  case case49 =>
    rename_i hpop hnil
    intro w2 hc
    have hpop2 : popA (VTy.anyValue Ctor.list) w2.σ = some [] := hc.2.1 ▸ hpop
    have hnil2 : w2.σ = [] := hc.2.1 ▸ hnil
    simp only [checkSeq, hpop, hpop2, hnil, hnil2, resCongr]
    exact True.intro
  case case50 =>
    rename_i sigs r w x body rest hpop
    intro w2 hc
    have hpop2 := hc.2.1 ▸ hpop
    simp only [checkSeq, hpop, hpop2, resCongr]
  case case51 =>
    rename_i sigs r w x elems body rest ih
    intro w2 hc
    rw [checkSeq, checkSeq]
    exact ih w2 hc
  case case52 =>
    rename_i sigs r w rest hσ
    intro w2 hc
    have hσ2 : w2.σ = [] := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, resCongr]
  case case53 =>
    rename_i sigs r w rest ts σ' hσ ih1
    intro w2 hc
    have hσ2 : w2.σ = ts :: σ' := hc.2.1 ▸ hσ
    simp only [checkSeq, hσ, hσ2, resCongr]
    refine foldl_mergeTC_resCongr ts
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w with σ := σ' } rest
        | .isValue (.boolean Bool.false) | .anyValue .bool =>
            markDebt "assert obligation not discharged"
              (checkSeq sigs r { w with σ := σ' } rest)
        | _ => .reject .kAssert "assert: verdict is not boolean")
      (fun a =>
        match a with
        | .isValue (.boolean Bool.true) =>
            checkSeq sigs r { w2 with σ := σ' } rest
        | .isValue (.boolean Bool.false) | .anyValue .bool =>
            markDebt "assert obligation not discharged"
              (checkSeq sigs r { w2 with σ := σ' } rest)
        | _ => .reject .kAssert "assert: verdict is not boolean") vacOk ?_
    intro a ha
    cases a with
    | isValue bv =>
        cases bv with
        | boolean b =>
            cases b with
            | true => exact ih1 _ (worldCongr_sigma_update hc σ')
            | false => exact markDebt_resCongr (ih1 _ (worldCongr_sigma_update hc σ'))
        | undefined | null | listV _ | number _ | str _ | obj _
        | descV _ | compl _ _ => exact True.intro
    | anyValue c =>
        cases c with
        | bool => exact markDebt_resCongr (ih1 _ (worldCongr_sigma_update hc σ'))
        | _ => exact True.intro
    | complN _ | complT | desc _ | notPresent => exact True.intro
  case case54 =>
    rename_i hstep
    intro w2 hc
    simp only [checkSeq, hstep]
    cases hs2 : step1 _ _ w2 with
    | none => simp only [hs2, resCongr]
    | some ws2 =>
        exact absurd (step1_congr hc) (by
          rw [hstep, hs2]
          simp [optWorldsCongr])
  case case55 =>
    rename_i hstep ih
    intro w2 hc
    simp only [checkSeq, hstep]
    cases hs2 : step1 _ _ w2 with
    | none =>
        exact absurd (step1_congr hc) (by
          rw [hstep, hs2]
          simp [optWorldsCongr])
    | some ws2 =>
        exact forkTC_congr (fallsCongr_of_step1_congr hc hstep hs2)
          (fun {u1 u2} hu => ih u1 u2 hu)
  case case56 =>
    rename_i sigs r w writes body rest site Γstar site' why hbody ihRound ihBody
    intro w2 hc
    have hΓstar : ∀ x, tyLookup (iterRound (joinRound w.η sigs r body
        writes w.σ) (bigBound body) w.Γ) x
        = tyLookup (iterRound (joinRound w2.η sigs r body writes w2.σ)
            (bigBound body) w2.Γ) x := by
      rw [← hc.1, ← hc.2.1]
      exact iterRound_lookup_congr ihRound (bigBound body) w.Γ w2.Γ
        (fun x => hc.2.2 x)
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.reject site' why := hbody
    cases hb2 : checkSeq sigs r
        { η := w2.η, Γ := iterRound (joinRound w2.η sigs r body writes
            w2.σ) (bigBound body) w2.Γ, σ := w2.σ } body with
    | reject s2 why2 =>
        simp only [checkLoopFixed, hb, hb2, resCongr]
    | flows fb2 =>
        have h2 := ihBody { η := w2.η, Γ := iterRound (joinRound w2.η
          sigs r body writes w2.σ) (bigBound body) w2.Γ, σ := w2.σ }
          ⟨hc.1, hc.2.1, hΓstar⟩
        rw [hb, hb2] at h2
        exact False.elim h2
  case case57 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks fr hrest
      ihRound ihBody ihRest
    intro w2 hc
    have hΓstar : ∀ x, tyLookup (iterRound (joinRound w.η sigs r body
        writes w.σ) (bigBound body) w.Γ) x
        = tyLookup (iterRound (joinRound w2.η sigs r body writes w2.σ)
            (bigBound body) w2.Γ) x := by
      rw [← hc.1, ← hc.2.1]
      exact iterRound_lookup_congr ihRound (bigBound body) w.Γ w2.Γ
        (fun x => hc.2.2 x)
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    have hr : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η (iterRound (joinRound w.η sigs
            r body writes w.σ) (bigBound body) w.Γ) fb.falls writes,
          σ := w.σ } rest
        = TCResult.flows fr := hrest
    cases hb2 : checkSeq sigs r
        { η := w2.η, Γ := iterRound (joinRound w2.η sigs r body writes
            w2.σ) (bigBound body) w2.Γ, σ := w2.σ } body with
    | reject s2 why2 =>
        have h2 := ihBody { η := w2.η, Γ := iterRound (joinRound w2.η
          sigs r body writes w2.σ) (bigBound body) w2.Γ, σ := w2.σ }
          ⟨hc.1, hc.2.1, hΓstar⟩
        rw [hb, hb2] at h2
        exact False.elim h2
    | flows fb2 =>
        have hfb : fallsCongr fb.falls fb2.falls := by
          have h2 := ihBody { η := w2.η, Γ := iterRound (joinRound w2.η
            sigs r body writes w2.σ) (bigBound body) w2.Γ, σ := w2.σ }
            ⟨hc.1, hc.2.1, hΓstar⟩
          rw [hb, hb2] at h2
          exact h2
        have hstacks2 : worldsStacksEmpty fb2.falls = true := by
          rw [← worldsStacksEmpty_congr hfb]
          exact hstacks
        have hwj : worldCongr
            { η := w.η,
              Γ := loopJoinEnv w.η
                (iterRound (joinRound w.η sigs r body writes w.σ)
                  (bigBound body) w.Γ) fb.falls writes,
              σ := w.σ }
            { η := w2.η,
              Γ := loopJoinEnv w2.η
                (iterRound (joinRound w2.η sigs r body writes w2.σ)
                  (bigBound body) w2.Γ) fb2.falls writes,
              σ := w2.σ } :=
          worldCongr_join
            (⟨hc.1, hc.2.1, hΓstar⟩ :
              worldCongr
                { η := w.η,
                  Γ := iterRound (joinRound w.η sigs r body writes w.σ)
                    (bigBound body) w.Γ,
                  σ := w.σ }
                { η := w2.η,
                  Γ := iterRound (joinRound w2.η sigs r body writes
                    w2.σ) (bigBound body) w2.Γ,
                  σ := w2.σ }) hfb
        cases hr2 : checkSeq sigs r
            { η := w2.η,
              Γ := loopJoinEnv w2.η
                (iterRound (joinRound w2.η sigs r body writes w2.σ)
                  (bigBound body) w2.Γ) fb2.falls writes,
              σ := w2.σ } rest with
        | reject s2 why2 =>
            have h2 := ihRest
              { η := w2.η,
                Γ := loopJoinEnv w2.η
                  (iterRound (joinRound w2.η sigs r body writes w2.σ)
                    (bigBound body) w2.Γ) fb2.falls writes,
                σ := w2.σ } hwj
            rw [hr, hr2] at h2
            exact False.elim h2
        | flows fr2 =>
            have h2 := ihRest
              { η := w2.η,
                Γ := loopJoinEnv w2.η
                  (iterRound (joinRound w2.η sigs r body writes w2.σ)
                    (bigBound body) w2.Γ) fb2.falls writes,
                σ := w2.σ } hwj
            rw [hr, hr2] at h2
            simp only [checkLoopFixed, hb, hstacks, hr, hb2, hstacks2,
              hr2, resCongr]
            exact h2
  case case58 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks hrest
      ihRound ihBody ihRest
    intro w2 hc
    have hΓstar : ∀ x, tyLookup (iterRound (joinRound w.η sigs r body
        writes w.σ) (bigBound body) w.Γ) x
        = tyLookup (iterRound (joinRound w2.η sigs r body writes w2.σ)
            (bigBound body) w2.Γ) x := by
      rw [← hc.1, ← hc.2.1]
      exact iterRound_lookup_congr ihRound (bigBound body) w.Γ w2.Γ
        (fun x => hc.2.2 x)
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    cases hb2 : checkSeq sigs r
        { η := w2.η, Γ := iterRound (joinRound w2.η sigs r body writes
            w2.σ) (bigBound body) w2.Γ, σ := w2.σ } body with
    | reject s2 why2 =>
        have h2 := ihBody { η := w2.η, Γ := iterRound (joinRound w2.η
          sigs r body writes w2.σ) (bigBound body) w2.Γ, σ := w2.σ }
          ⟨hc.1, hc.2.1, hΓstar⟩
        rw [hb, hb2] at h2
        exact False.elim h2
    | flows fb2 =>
        have hfb : fallsCongr fb.falls fb2.falls := by
          have h2 := ihBody { η := w2.η, Γ := iterRound (joinRound w2.η
            sigs r body writes w2.σ) (bigBound body) w2.Γ, σ := w2.σ }
            ⟨hc.1, hc.2.1, hΓstar⟩
          rw [hb, hb2] at h2
          exact h2
        have hstacks2 : worldsStacksEmpty fb2.falls = true := by
          rw [← worldsStacksEmpty_congr hfb]
          exact hstacks
        have hwj : worldCongr
            { η := w.η,
              Γ := loopJoinEnv w.η
                (iterRound (joinRound w.η sigs r body writes w.σ)
                  (bigBound body) w.Γ) fb.falls writes,
              σ := w.σ }
            { η := w2.η,
              Γ := loopJoinEnv w2.η
                (iterRound (joinRound w2.η sigs r body writes w2.σ)
                  (bigBound body) w2.Γ) fb2.falls writes,
              σ := w2.σ } :=
          worldCongr_join
            (⟨hc.1, hc.2.1, hΓstar⟩ :
              worldCongr
                { η := w.η,
                  Γ := iterRound (joinRound w.η sigs r body writes w.σ)
                    (bigBound body) w.Γ,
                  σ := w.σ }
                { η := w2.η,
                  Γ := iterRound (joinRound w2.η sigs r body writes
                    w2.σ) (bigBound body) w2.Γ,
                  σ := w2.σ }) hfb
        cases hr1 : checkSeq sigs r
            { η := w.η,
              Γ := loopJoinEnv w.η
                (iterRound (joinRound w.η sigs r body writes w.σ)
                  (bigBound body) w.Γ) fb.falls writes,
              σ := w.σ } rest with
        | flows fr =>
            exact absurd hr1 (hrest fr)
        | reject s1 why1 =>
            cases hr2 : checkSeq sigs r
                { η := w2.η,
                  Γ := loopJoinEnv w2.η
                    (iterRound (joinRound w2.η sigs r body writes w2.σ)
                      (bigBound body) w2.Γ) fb2.falls writes,
                  σ := w2.σ } rest with
            | reject s2' why2' =>
                have hL : checkLoopFixed sigs r w writes body rest site
                    = TCResult.reject s1 why1 := by
                  simp only [checkLoopFixed, hb, if_pos hstacks, hr1]
                have hR : checkLoopFixed sigs r w2 writes body rest site
                    = TCResult.reject s2' why2' := by
                  simp only [checkLoopFixed, hb2, if_pos hstacks2, hr2]
                rw [hL, hR]
                exact True.intro
            | flows fr2 =>
                have h2 : resCongr (checkSeq sigs r
                    { η := w.η,
                      Γ := loopJoinEnv w.η
                        (iterRound (joinRound w.η sigs r body writes w.σ)
                          (bigBound body) w.Γ) fb.falls writes,
                      σ := w.σ } rest)
                    (checkSeq sigs r
                      { η := w2.η,
                        Γ := loopJoinEnv w2.η
                          (iterRound (joinRound w2.η sigs r body writes w2.σ)
                            (bigBound body) w2.Γ) fb2.falls writes,
                        σ := w2.σ } rest) :=
                  ihRest
                    { η := w2.η,
                      Γ := loopJoinEnv w2.η
                        (iterRound (joinRound w2.η sigs r body writes w2.σ)
                          (bigBound body) w2.Γ) fb2.falls writes,
                      σ := w2.σ } hwj
                rw [hr2, hr1] at h2
                exact False.elim h2
  case case59 =>
    rename_i sigs r w writes body rest site Γstar fb hbody hstacks
      ihRound ihBody
    intro w2 hc
    have hΓstar : ∀ x, tyLookup (iterRound (joinRound w.η sigs r body
        writes w.σ) (bigBound body) w.Γ) x
        = tyLookup (iterRound (joinRound w2.η sigs r body writes w2.σ)
            (bigBound body) w2.Γ) x := by
      rw [← hc.1, ← hc.2.1]
      exact iterRound_lookup_congr ihRound (bigBound body) w.Γ w2.Γ
        (fun x => hc.2.2 x)
    have hb : checkSeq sigs r
        { η := w.η, Γ := iterRound (joinRound w.η sigs r body writes w.σ)
            (bigBound body) w.Γ, σ := w.σ } body
        = TCResult.flows fb := hbody
    cases hb2 : checkSeq sigs r
        { η := w2.η, Γ := iterRound (joinRound w2.η sigs r body writes
            w2.σ) (bigBound body) w2.Γ, σ := w2.σ } body with
    | reject s2 why2 =>
        simp only [checkLoopFixed, hb, if_neg hstacks, hb2, resCongr]
    | flows fb2 =>
        have hfb : fallsCongr fb.falls fb2.falls := by
          have h2 := ihBody { η := w2.η, Γ := iterRound (joinRound w2.η
            sigs r body writes w2.σ) (bigBound body) w2.Γ, σ := w2.σ }
            ⟨hc.1, hc.2.1, hΓstar⟩
          rw [hb, hb2] at h2
          exact h2
        have hstacks2 : ¬(worldsStacksEmpty fb2.falls = true) := by
          rw [← worldsStacksEmpty_congr hfb]
          exact hstacks
        simp only [checkLoopFixed, hb, if_neg hstacks, hb2,
          if_neg hstacks2, resCongr]
  case case60 =>
    rename_i η sigs r body writes σ Γ a hbody ih1
    intro Γ2 hlk
    refine joinRound_lookup_congr hlk ?_
    exact ih1 { η := η, Γ := Γ2, σ := σ } ⟨rfl, rfl, hlk⟩
  case case61 =>
    rename_i η sigs r body writes σ Γ s why hbody ih1
    intro Γ2 hlk
    exact joinRound_lookup_congr hlk
      (ih1 { η := η, Γ := Γ2, σ := σ } ⟨rfl, rfl, hlk⟩)
  case case62 =>
    rename_i ih
    intro w2 hc
    rw [checkForList, checkForList]
    exact ih w2 hc
  case case63 =>
    rename_i sigs r w x body rest v vs' s why hblock ihblock
    intro w2 hc
    cases hb2 : checkSeq sigs r w2 (.kEval (.const v) :: .kSet x :: body) with
    | reject s2 why2 =>
        simp only [checkForList, hblock, hb2, resCongr]
    | flows fb2 =>
        have h2 := ihblock _ hc
        rw [hblock, hb2] at h2
        exact False.elim h2
  case case64 =>
    rename_i sigs r w x body rest v vs' fb hblock ihblock ih
    intro w2 hc
    cases hb2 : checkSeq sigs r w2 (.kEval (.const v) :: .kSet x :: body) with
    | reject s2 why2 =>
        have h2 := ihblock _ hc
        rw [hblock, hb2] at h2
        exact False.elim h2
    | flows fb2 =>
        have hfb : fallsCongr fb.falls fb2.falls := by
          have h2 := ihblock _ hc
          rw [hblock, hb2] at h2
          exact h2
        simp only [checkForList, hblock, hb2, resCongr]
        exact foldl_mergeTC_fallsCongr fb.falls fb2.falls hfb
          (fun u => checkForList sigs r u x body rest vs')
          (fun u1 u2 hu => ih u1 u2 hu) noFlows noFlows True.intro
/-- THE CLOSEDNESS LEMMA: at a STABILIZED join, the join round at
    the joined world is closed. The stability makes w and its
    joined world worldCongruent; the complete resCongruence layer
    transfers the body's verdict and gives fallsCongruent falls;
    loopJoinEnv_congr_falls then gives lookup agreement of the two
    join rounds — the joined world's round reproduces the stable
    join. This is the invariant-closure step of the fuel
    dominations. -/
theorem join_round_closed (sigs : SigTable) (r : Ty) (w : World)
    (body : List Instr) (writes : List «String»)
    (fb : Flows) (hbody : checkSeq sigs r w body = TCResult.flows fb)
    (hst : envStable (loopJoinEnv w.η w.Γ fb.falls writes) w.Γ
      = Bool.true) :
    ∃ fbj : Flows,
      checkSeq sigs r
        { η := w.η,
          Γ := loopJoinEnv w.η w.Γ fb.falls writes,
          σ := w.σ }
        body = TCResult.flows fbj
      ∧ ∀ (x : «String»),
          tyLookup (loopJoinEnv w.η
            (loopJoinEnv w.η w.Γ fb.falls writes) fbj.falls writes) x
            = tyLookup (loopJoinEnv w.η w.Γ fb.falls writes) x := by
  have hwj : worldCongr w
      { η := w.η,
        Γ := loopJoinEnv w.η w.Γ fb.falls writes,
        σ := w.σ } :=
    ⟨rfl, rfl, fun x =>
      (envStable_lookup_eq
        (Γ' := loopJoinEnv w.η w.Γ fb.falls writes) (Γ := w.Γ) hst x).symm⟩
  have hres := checkSeq_resCongr sigs r w body
    { η := w.η,
      Γ := loopJoinEnv w.η w.Γ fb.falls writes,
      σ := w.σ }
    hwj
  rw [hbody] at hres
  cases hresj : checkSeq sigs r
      { η := w.η,
        Γ := loopJoinEnv w.η w.Γ fb.falls writes,
        σ := w.σ }
      body with
  | reject s why =>
      rw [hresj] at hres
      exact (hres : False).elim
  | flows fbj =>
      rw [hresj] at hres
      refine ⟨fbj, rfl, ?_⟩
      exact loopJoinEnv_congr_falls
        (envStable_lookup_eq
          (Γ' := loopJoinEnv w.η w.Γ fb.falls writes) (Γ := w.Γ) hst)
        (fallsCongr_symm hres)

-- (case60's toolkit continues)

/-- A total lookup agreement gives envStable (the local copy —
    the congruence layer's envStable_of_lookup_eq comes later in
    the file). -/
theorem envStable_of_lookupEq {Γ' Γ : TyEnv}
    (h : ∀ (x : «String»), tyLookup Γ' x = tyLookup Γ x) :
    envStable Γ' Γ = true := by
  unfold envStable
  refine List.all_eq_true.mpr ?_
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨x, t⟩ := p
    show (tyLookup Γ' x == tyLookup Γ x) = true
    rw [h x]
    simp
  · obtain ⟨x, t⟩ := p
    show (tyLookup Γ' x == tyLookup Γ x) = true
    rw [h x]
    simp

/-- fallsCongr's membership transfer: a fall of the left list has
    a congruent partner in the right. -/
theorem fallsCongr_mem : ∀ (fs1 fs2 : Worlds), fallsCongr fs1 fs2 →
    ∀ (v' : World), v' ∈ fs1 → ∃ (v : World), v ∈ fs2 ∧ worldCongr v' v := by
  intro fs1
  induction fs1 with
  | nil => intro fs2 h v' hv'; exact absurd hv' (by simp)
  | cons u1 fs1' ih =>
      intro fs2 h v' hv'
      cases fs2 with
      | nil => exact absurd h (by simp [fallsCongr])
      | cons u2 fs2' =>
          obtain ⟨hc, hfs⟩ := h
          rcases List.mem_cons.mp hv' with rfl | hm
          · exact ⟨u2, List.mem_cons_self .., hc⟩
          · obtain ⟨v, hv, hcv⟩ := ih fs2' hfs v' hm
            exact ⟨v, List.mem_cons_of_mem _ hv, hcv⟩

/-- specLeR transfers across a resCongruent LEFT result: the
    escape survives (the resCongr keeps the verdicts aligned) and
    the falls' coverage transfers by the worldCongr-to-worldLe
    left-transfer. -/
theorem specLeR_resCongr_left {A' A B : TCResult} (h : resCongr A' A)
    (hle : specLeR A B) : specLeR A' B := by
  cases B with
  | reject s why => exact True.intro
  | flows fb =>
      cases A' with
      | reject s' why' => exact Or.inl ⟨s', why', rfl⟩
      | flows f' =>
          cases A with
          | reject s why => exact absurd h (by simp [resCongr])
          | flows f =>
              cases hle with
              | inl hrej => exact absurd hrej (by simp)
              | inr hspec =>
                  refine Or.inr ?_
                  refine fun v' hv' => ?_
                  obtain ⟨v, hv, hcv⟩ := fallsCongr_mem _ _ h v' hv'
                  obtain ⟨u, hu, hle2⟩ := hspec v hv
                  refine ⟨u, hu, ?_⟩
                  exact worldLe_lookupCongr_left
                    (fun x => hcv.2.2 x) hcv.2.1 hcv.1 hle2

/-- The exit-maps' congruence: congruent tail verdicts give
    congruent exit-maps (the resCongr reads the falls only). -/
theorem exit_map_resCongr {sigs : SigTable} {r : Ty} {wa wb : World}
    {rest : List Instr} {fba fbb : Flows}
    (h : resCongr (checkSeq sigs r wa rest) (checkSeq sigs r wb rest)) :
    resCongr
      (match checkSeq sigs r wa rest with
       | .flows fr' => .flows
           { exits := fba.exits || fr'.exits
           , throws := fba.throws || fr'.throws
           , falls := fr'.falls
           , assumes := fba.assumes ++ fr'.assumes }
       | res => res)
      (match checkSeq sigs r wb rest with
       | .flows fr'' => .flows
           { exits := fbb.exits || fr''.exits
           , throws := fbb.throws || fr''.throws
           , falls := fr''.falls
           , assumes := fbb.assumes ++ fr''.assumes }
       | res => res) := by
  cases ha : checkSeq sigs r wa rest with
  | reject s why =>
      rw [ha] at h
      cases hb : checkSeq sigs r wb rest with
      | reject s2 why2 => exact True.intro
      | flows fb2 =>
          rw [hb] at h
          exact absurd h (by simp [resCongr])
  | flows fa =>
      rw [ha] at h
      cases hb : checkSeq sigs r wb rest with
      | reject s2 why2 =>
          rw [hb] at h
          exact absurd h (by simp [resCongr])
      | flows fb =>
          rw [hb] at h
          exact h

set_option maxHeartbeats 4000000 in
/-- specLe is transitive (the falls' covering composes through
    the worldLe's transitivity). -/
theorem specLe_trans {a b c : TCResult} (h1 : specLe a b) (h2 : specLe b c) :
    specLe a c := by
  cases c with
  | reject s w => exact True.intro
  | flows fc =>
      cases b with
      | reject s w => exact h2.elim
      | flows fb =>
          cases a with
          | reject s' w' => exact h1.elim
          | flows fa =>
              intro v hv
              obtain ⟨u, hu, hle⟩ := h1 v hv
              obtain ⟨z, hz, hle2⟩ := h2 u hu
              exact ⟨z, hz, worldLe_trans hle hle2⟩

theorem checkSeq_specialize (sigs : SigTable) (r : Ty) (w : World) (seq : List Instr)
    (hsc : sigParamsClosed sigs) :
    ∀ (w' : World), worldLe w' w →
      specLe (checkSeq sigs r w' seq) (checkSeq sigs r w seq) := by
  induction sigs, r, w, seq using checkSeq.induct
  case motive2 => rename_i sigs r w writes body rest site; exact (sigParamsClosed sigs → ∀ w', worldLe w' w → specLeR (checkLoopFixed sigs r w' writes body rest site) (checkLoopFixed sigs r w writes body rest site) : Prop)
  case motive3 => rename_i η sigs r body writes σ Γ; exact (True : Prop)
  case motive4 => rename_i sigs r w x body rest elems; exact (sigParamsClosed sigs → ∀ w', worldLe w' w → specLe (checkForList sigs r w' x body rest elems) (checkForList sigs r w x body rest elems) : Prop)
  case case1 =>
    rename_i sigs r w
    intro w' h
    simp only [checkSeq]
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨w, List.mem_singleton.mpr rfl, h⟩
  case case2 =>
    rename_i sigs r w tail ts σ' hσ hle
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
    rw [hσ] at hσle
    cases hσ' : w'.σ with
    | nil => rw [hσ'] at hσle; cases hσle
    | cons t' σ'' =>
        rw [hσ'] at hσle
        obtain ⟨hslot, -⟩ := hσle
        have hle' : tmoves t' r = Bool.true := tmoves_trans hslot.1 hle
        simp [checkSeq, hσ, hσ', hle, hle', specLe]
  case case6 =>
    rename_i sigs r w t e rest ts σ' hσ ih2 ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
    rw [hσ] at hσle
    rw [hσ] at hcovσ
    cases hσ' : w'.σ with
    | nil => rw [hσ'] at hσle; cases hσle
    | cons t' σ'' =>
        rw [hσ'] at hσle
        rw [hσ'] at hcovσ
        obtain ⟨hslot, hσ''le⟩ := hσle
        obtain ⟨-, hcovσ''⟩ := hcovσ
        have hbr : worldLe { w' with σ := σ'' } { w with σ := σ' } :=
          ⟨hη, hΓ, hσ''le, hcovΓ, hcovσ''⟩
        have ht : specLe (checkSeq sigs r { w' with σ := σ'' } (t ++ rest))
            (checkSeq sigs r { w with σ := σ' } (t ++ rest)) := ih2 hsc _ hbr
        have he : specLe (checkSeq sigs r { w' with σ := σ'' } (e ++ rest))
            (checkSeq sigs r { w with σ := σ' } (e ++ rest)) := ih1 hsc _ hbr
        have hmate : ∀ b ∈ t', ∃ a ∈ ts, tmovesV b a = Bool.true :=
          tyLe_cov_atoms hslot.1
        cases hc : ts.foldl
            (fun acc a => mergeTC acc (iteVerdict sigs r t e rest σ' w a)) vacOk with
        | reject s why =>
            simp only [checkSeq, hσ, hσ']
            change specLe
              (t'.foldl (fun acc a =>
                mergeTC acc (iteVerdict sigs r t e rest σ'' w' a)) vacOk)
              (ts.foldl (fun acc a =>
                mergeTC acc (iteVerdict sigs r t e rest σ' w a)) vacOk)
            rw [hc]
            exact trivial
        | flows fr =>
            obtain ⟨fr', hfr', hcov⟩ :=
              fold_specLe_vac (J := fun a => iteVerdict sigs r t e rest σ' w a)
                (J' := fun a => iteVerdict sigs r t e rest σ'' w' a)
                (R := fun b a => tmovesV b a = Bool.true)
                ts t' fr hmate
                (fun b a hba => iteVerdict_spec ht he hba) hc
            simp only [checkSeq, hσ, hσ']
            change specLe
              (t'.foldl (fun acc a =>
                mergeTC acc (iteVerdict sigs r t e rest σ'' w' a)) vacOk)
              (ts.foldl (fun acc a =>
                mergeTC acc (iteVerdict sigs r t e rest σ' w a)) vacOk)
            rw [hfr', hc]
            exact hcov
  case case3 =>
    rename_i sigs r w tail ts σ' hσ hnt
    intro w' h
    simp only [checkSeq, hσ]
    rw [if_neg hnt]
    exact trivial
  case case4 =>
    rename_i sigs r w tail hσ
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
    rw [hσ] at hσle
    cases hσ' : w'.σ with
    | nil => simp only [checkSeq, hσ, hσ']; exact trivial
    | cons t' σ'' => rw [hσ'] at hσle; cases hσle
  case case5 =>
    rename_i sigs r w t e rest hσ
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
    rw [hσ] at hσle
    cases hσ' : w'.σ with
    | nil => simp only [checkSeq, hσ, hσ']; exact trivial
    | cons t' σ'' => rw [hσ'] at hσle; cases hσle
  case case7 =>
    rename_i sigs r w x rest hlook ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hlook' : tyLookup w'.Γ x = none := by
      have hex := hΓ.1 x
      rw [hlook] at hex
      cases hl : tyLookup w'.Γ x with
      | none => rfl
      | some S => rw [hl] at hex; simp at hex
    have hpush : worldLe { w' with σ := [.isValue (.boolean Bool.true)] :: w'.σ }
        { w with σ := [.isValue (.boolean Bool.true)] :: w.σ } :=
      ⟨hη, hΓ, stackLe_cons_intro (slotLe_refl _) hσle, hcovΓ,
        stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
    simp only [checkSeq, hlook, hlook']
    exact ih1 hsc _ hpush
  case case8 =>
    rename_i sigs r w x rest S hlook ih1
    intro w' h
    have hΓ := h.2.1
    have hσle := h.2.2.1
    obtain ⟨S', hlook', -⟩ := envLe_lookup_cov_full hΓ hlook
    simp only [checkSeq, hlook, hlook']
    exact fork_specLe (fun v' hv' => split1_cov h hv')
      (fun hne => split1_ne_of_worldLe (T := [.notPresent])
        (by intro b hb; simp only [List.mem_singleton] at hb; subst hb; rfl) h hne)
      (fun u' u hu => ih1 u hsc u' hu)
  case case9 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_5]
    exact ih1 hsc w' h
  case case10 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_6]
    exact ih1 hsc w' h
  case case11 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_7]
    exact ih1 hsc w' h
  case case12 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_8]
    exact ih1 hsc w' h
  case case13 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_9]
    exact ih1 hsc w' h
  case case14 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_10]
    exact ih1 hsc w' h
  case case15 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_11]
    exact ih1 hsc w' h
  case case16 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_12]
    exact ih1 hsc w' h
  case case17 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_13]
    exact ih1 hsc w' h
  case case18 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_14]
    exact ih1 hsc w' h
  case case19 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_15]
    exact ih1 hsc w' h
  case case20 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_16]
    exact ih1 hsc w' h
  case case21 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_17]
    exact ih1 hsc w' h
  case case22 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_18]
    exact ih1 hsc w' h
  case case23 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_19]
    exact ih1 hsc w' h
  case case24 =>
    rename_i sigs r w x rest ih1
    intro w' h
    simp only [checkSeq.eq_20]
    exact ih1 hsc w' h
  case case25 =>
    rename_i sigs r w b f x rest hfused ih1
    intro w' h
    simp only [checkSeq.eq_21]
    simp only [ite_eq_left hfused]
    exact ih1 hsc w' h
  case case26 =>
    rename_i sigs r w b f x rest hf hnone
    intro w' h
    obtain ⟨-, hΓ, -, -, -⟩ := h
    cases hreff : typeOfE sigs w'.Γ
        (.isBoolVal b (.call f [.nv x])) with
    | none =>
        simp only [checkSeq.eq_21, ite_eq_right hf, hnone, hreff]
        exact trivial
    | some t' =>
        exfalso
        cases hcall' : typeOfE sigs w'.Γ (.call f [.nv x]) with
        | none => simp [typeOfE, hcall'] at hreff
        | some tc' =>
            cases hl' : tyLookup w'.Γ x with
            | none =>
                have hn : typeOfE sigs w'.Γ (.call f [.nv x]) = none := by
                  cases hsf : sigFind sigs f <;> simp [typeOfE, typesOf, hl', hsf]
                rw [hn] at hcall'
                cases hcall'
            | some tl' =>
                have hpres := hΓ.1 x
                rw [hl'] at hpres
                cases hl : tyLookup w.Γ x with
                | none => simp [hl] at hpres
                | some tl =>
                    have hslot : slotLe tl' tl := by
                      refine ⟨?_, ?_⟩
                      · obtain ⟨u, hu, hule⟩ := hΓ.2.1 x tl' (by simp [hl'])
                        rw [hl] at hu
                        have htu : tl = u := by simpa using hu
                        subst u
                        exact hule
                      · intro hne hnil
                        obtain ⟨u, hu, hune, _⟩ := hΓ.2.2 x tl (by simp [hl]) hne
                        have hutl : u = tl' := by
                          rw [hl'] at hu
                          simpa using hu.symm
                        exact hune (by rw [hutl, hnil])
                    have hslots : slotsLe [tl'] [tl] := ⟨hslot, True.intro⟩
                    cases hsig : sigFind sigs f with
                    | none => simp [typeOfE, hsig] at hcall'
                    | some pair =>
                        obtain ⟨ps, retj⟩ := pair
                        simp only [typeOfE, hsig, typesOf, hl'] at hcall'
                        have hg' : (leTy [tl'] ps ||
                            [Expr.nv x].length == ps.length - 1 &&
                              leTy [tl'] ps.dropLast) = Bool.true := by
                          cases hg : (leTy [tl'] ps ||
                            [Expr.nv x].length == ps.length - 1 &&
                              leTy [tl'] ps.dropLast) with
                          | false =>
                              have hng : ¬(leTy [tl'] ps ||
                                  [Expr.nv x].length == ps.length - 1 &&
                                    leTy [tl'] ps.dropLast) = Bool.true := by
                                intro htrue
                                rw [hg] at htrue
                                cases htrue
                              rw [ite_eq_right hng] at hcall'
                              cases hcall'
                          | true => rfl
                        have hgc : (leTy [tl] ps ||
                            ([Expr.nv x].length == ps.length - 1 &&
                              leTy [tl] ps.dropLast)) = Bool.true := by
                          rw [Bool.or_eq_true] at hg'
                          cases hg' with
                          | inl hA =>
                              have hA' : leTy [tl] ps = Bool.true :=
                                leTy_up_closed hslots
                                  (fun p hp => (hsc f ps retj hsig).1 p hp) hA
                              simp [hA']
                          | inr hB =>
                              obtain ⟨hlen, hdl⟩ := (Bool.and_eq_true _ _) |>.mp hB
                              have hdl' : leTy [tl] ps.dropLast = Bool.true :=
                                leTy_up_closed hslots
                                  (fun p hp => (hsc f ps retj hsig).1 p
                                    (mem_dropLast_subset ps hp)) hdl
                              rw [Bool.or_eq_true]
                              exact Or.inr (by
                                rw [Bool.and_eq_true]
                                exact ⟨hlen, hdl'⟩)
                        have hcoarse : typeOfE sigs w.Γ (.call f [.nv x]) =
                            some (complPayload retj) := by
                          simp only [typeOfE, hsig, typesOf, hl]
                          rw [ite_eq_left hgc]
                        have hcoarseTop : typeOfE sigs w.Γ
                            (.isBoolVal b (.call f [.nv x])) =
                            some [.anyValue .bool] := by
                          simp [typeOfE, hcoarse]
                        rw [hcoarseTop] at hnone
                        cases hnone
  case case27 =>
    rename_i sigs r w b f x rest hf S hsome ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    obtain ⟨S', hsome', hslot, hscov⟩ := typeOfE_cov sigs w'.Γ w.Γ
      (.isBoolVal b (.call f [.nv x])) hΓ hcovΓ S hsome
    have hpush : worldLe { w' with σ := normalizeTy w'.η S' :: w'.σ }
        { w with σ := normalizeTy w.η S :: w.σ } := by
      have hnorm : normalizeTy w'.η S = normalizeTy w.η S :=
        congrArg (fun ξ => normalizeTy ξ S) hη
      rw [← hnorm]
      exact ⟨hη, hΓ,
        stackLe_cons_intro (normalizeTy_slotLe hslot hscov) hσle, hcovΓ,
        stackCov_cons_intro (normalizeTy_cov hscov) hcovσ⟩
    have hpt : specLe (checkSeq sigs r { w' with σ := normalizeTy w'.η S' :: w'.σ } rest)
        (checkSeq sigs r { w with σ := normalizeTy w.η S :: w.σ } rest) :=
      ih1 hsc _ hpush
    simp only [checkSeq.eq_21]
    simp only [ite_eq_right hf]
    simp only [hsome, hsome']
    exact markThrow_specLe sigs _ hpt
  case case31 =>
    rename_i sigs r w x rest f b dec hdec ih1
    intro w' h
    have hη := h.1
    have hdec' : predDecide w'.η f = some dec := by
      rw [hη]; exact hdec
    simp only [checkSeq.eq_24, hdec, hdec']
    exact fork_specLe
      (fun v' hv' => splitP1Und_cov (DecAgree_predDecide hdec) h hv')
      (fun hne => splitP1Und_ne_of_worldLe h hne) (fun u' u hu => ih1 u hsc u' hu)
  case case32 =>
    rename_i sigs r w x rest f b hdec hlook
    intro w' h
    obtain ⟨-, hΓ, -, -, -⟩ := h
    have hlook' : tyLookup w'.Γ x = none := by
      have hex := hΓ.1 x
      rw [hlook] at hex
      cases hl : tyLookup w'.Γ x with
      | none => rfl
      | some S => rw [hl] at hex; simp at hex
    simp only [checkSeq.eq_24, hdec, hlook, hlook']
    exact trivial
  case case33 =>
    rename_i sigs r w x rest f b hdec S hlook ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hdec2 : predDecide w'.η f = predDecide w.η f := by rw [hη]
    obtain ⟨S', hlook', -⟩ := envLe_lookup_cov_full hΓ hlook
    have hpush : worldLe { w' with σ := [.anyValue .bool] :: w'.σ }
        { w with σ := [.anyValue .bool] :: w.σ } :=
      ⟨hη, hΓ, stackLe_cons_intro (slotLe_refl _) hσle, hcovΓ,
        stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
    simp only [checkSeq.eq_24, hdec, hdec2, hlook, hlook']
    exact ih1 hsc _ hpush
  case case34 =>
    rename_i sigs r w x rest dec hdec ih1
    intro w' h
    simp only [checkSeq.eq_25, hdec]
    exact fork_specLe (fun v' hv' => splitP1_cov (DecAgree_primDecide hdec) h hv')
      (fun hne => splitP1_ne_of_worldLe h hne) (fun u' u hu => ih1 u hsc u' hu)
  case case35 =>
    rename_i sigs r w x rest hdec hlook
    intro w' h
    exact absurd hlook (by simp [primDecide])
  case case36 =>
    rename_i sigs r w x rest hdec S hlook ih1
    intro w' h
    exact absurd hlook (by simp [primDecide])
  case case37 =>
    rename_i sigs r w x rest dec hdec ih1
    intro w' h
    simp only [checkSeq.eq_26, hdec]
    exact fork_specLe (fun v' hv' => splitP1_cov (DecAgree_primDecide hdec) h hv')
      (fun hne => splitP1_ne_of_worldLe h hne) (fun u' u hu => ih1 u hsc u' hu)
  case case38 =>
    rename_i sigs r w x rest hdec hlook
    intro w' h
    exact absurd hlook (by simp [primDecide])
  case case39 =>
    rename_i sigs r w x rest hdec S hlook ih1
    intro w' h
    exact absurd hlook (by simp [primDecide])
  case case40 =>
    rename_i sigs r w x p rest ps hT hpred hn hc ih1
    intro w' h
    have hbare := testTypeP_bare p hT
    simp only [checkSeq, hT]
    exact fork_specLe (fun v' hv' => split1_cov h hv')
      (fun hne => split1_ne_of_worldLe hbare h hne)
      (fun u' u hu => ih1 u hsc u' hu)
  case case41 =>
    rename_i sigs r w x p rest hT hlook hpred hn hc
    intro w' h
    obtain ⟨-, hΓ, -, -, -⟩ := h
    have hlook' : tyLookup w'.Γ x = none := by
      have hex := hΓ.1 x
      rw [hlook] at hex
      cases hl : tyLookup w'.Γ x with
      | none => rfl
      | some S => rw [hl] at hex; simp at hex
    simp only [checkSeq, hT, hlook, hlook']
    exact trivial
  case case42 =>
    rename_i sigs r w x p rest hT S hlook hpred hn hc ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    obtain ⟨S', hlook', -⟩ := envLe_lookup_cov_full hΓ hlook
    have hpush : worldLe { w' with σ := [.anyValue .bool] :: w'.σ }
        { w with σ := [.anyValue .bool] :: w.σ } :=
      ⟨hη, hΓ, stackLe_cons_intro (slotLe_refl _) hσle, hcovΓ,
        stackCov_cons_intro (tyCov_refl _ _) hcovσ⟩
    simp only [checkSeq, hT, hlook, hlook']
    exact ih1 hsc _ hpush
  case case28 =>
    rename_i sigs r w c body rest ih_body ih_bodyJ ih_rest ih_restJ
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
    have hentry : ∀ t, typeOfE sigs w.Γ c = some t →
        ∃ t', typeOfE sigs w'.Γ c = some t' ∧ slotLe t' t
          ∧ tyCov w'.η t' t := by
      intro t ht
      obtain ⟨t', ht', hslot, hscov⟩ :=
        typeOfE_cov sigs w'.Γ w.Γ c hΓ hcovΓ t ht
      exact ⟨t', ht', hslot, hscov⟩
    have hJ : worldLe
        { w' with Γ := (genericJoinEnv w'.η w'.Γ
            (match checkSeq sigs r w' body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) }
        { w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) } :=
      ⟨hη,
        genericJoinEnv_envLe
          (ws' := match checkSeq sigs r w' body with
            | .flows fb => fb.falls
            | .reject _ _ => [])
          (ws := match checkSeq sigs r w body with
            | .flows fb => fb.falls
            | .reject _ _ => []) hΓ,
        hσle,
        genericJoinEnv_envCov
          (ws' := match checkSeq sigs r w' body with
            | .flows fb => fb.falls
            | .reject _ _ => [])
          (ws := match checkSeq sigs r w body with
            | .flows fb => fb.falls
            | .reject _ _ => []) hcovΓ,
        hcovσ⟩
    simp only [checkSeq]
    exact markThrow_specLe sigs c <| checkRepeatWhileAux_specLe
      (entryTy' := typeOfE sigs w'.Γ c)
      (entryTy := typeOfE sigs w.Γ c)
      (bodyEntry' := checkSeq sigs r w' body)
      (bodyEntry := checkSeq sigs r w body)
      (bodyInvariant' := checkSeq sigs r
        { w' with Γ := (genericJoinEnv w'.η w'.Γ
          (match checkSeq sigs r w' body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } body)
      (bodyInvariant := checkSeq sigs r
        { w with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r w body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } body)
      (tailEntry' := fun _ => checkSeq sigs r w' rest)
      (tailEntry := fun _ => checkSeq sigs r w rest)
      (tailInvariant' := fun _ => checkSeq sigs r
        { w' with Γ := (genericJoinEnv w'.η w'.Γ
          (match checkSeq sigs r w' body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } rest)
      (tailInvariant := fun _ => checkSeq sigs r
        { w with Γ := (genericJoinEnv w.η w.Γ
          (match checkSeq sigs r w body with
           | .flows fb => fb.falls
           | .reject _ _ => []) (instrsWrites body)) } rest)
      hworld hentry
      (ih_body hsc w' hworld) (ih_bodyJ hsc _ hJ)
      (ih_rest hsc w' hworld) (ih_restJ hsc _ hJ)
  case case29 =>
    intro w' h
    simp [checkSeq, specLe, *]
  case case30 =>
    rename_i sigs r w ex rest n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 S hsome ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    obtain ⟨S', hsome', hslot, hscov⟩ :=
      typeOfE_cov sigs w'.Γ w.Γ ex hΓ hcovΓ S hsome
    have hpush : worldLe { w' with σ := normalizeTy w'.η S' :: w'.σ }
        { w with σ := normalizeTy w.η S :: w.σ } := by
      have hnorm : normalizeTy w'.η S = normalizeTy w.η S :=
        congrArg (fun ξ => normalizeTy ξ S) hη
      rw [← hnorm]
      exact ⟨hη, hΓ,
        stackLe_cons_intro (normalizeTy_slotLe hslot hscov) hσle, hcovΓ,
        stackCov_cons_intro (normalizeTy_cov hscov) hcovσ⟩
    simp only [checkSeq, hsome, hsome']
    exact markThrow_specLe sigs ex (ih1 hsc _ hpush)
  case case43 =>
    intro w' h
    simp [checkSeq, specLe, *]
  case case44 =>
    rename_i _c _body _rest hpop hnil
    intro w' h
    simp_all [checkSeq, popTy]
  case case45 =>
    rename_i hpopEq head tail w0 ih_body ih_bodyJ ih_rest ih_restJ dummy1 dummy2
    intro w' h
    have htail : tail = [] := by
      rw [w0] at hpopEq
      simp only [popTy] at hpopEq
      split at hpopEq
      · injection hpopEq with _
      · contradiction
    subst htail
    exact checkSeq_kRepeatTest_pop_specLe (w0 := ih_body) hsc hpopEq rfl
      ih_bodyJ ih_restJ dummy1 dummy2 w' h
  case case46 =>
    intro w' h
    simp [checkSeq, specLe, *]
  case case47 =>
    intro w' h
    simp [checkSeq, specLe, *]
  case case48 =>
    rename_i sigs r w x body rest hpop ts σ' hσ w₀ ih3 ih2 ih1
    intro w' h
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := h
    cases hσs : w.σ with
    | nil => simp [hσs, popA, popTy] at hpop
    | cons tc σc =>
        cases hσs' : w'.σ with
        | nil => exfalso; simp [hσs, hσs', stackLe] at hσle
        | cons tc' σc' =>
            rw [hσs] at hpop
            rw [hσs, hσs'] at hσle
            rw [hσs, hσs'] at hcovσ
            obtain ⟨hslot, hrest⟩ := hσle
            obtain ⟨hcovt, -⟩ := hcovσ
            have hnilc : σc = [] := by
              simp only [popA, popTy] at hpop
              split at hpop
              · exact Option.some.inj hpop
              · exact absurd hpop (by simp)
            subst hnilc
            have hpopc : popA (.anyValue .list) (tc :: []) = some [] := by
              simpa [popA] using hpop
            obtain ⟨hnil2, hpop2⟩ := popTy_some_nil_cov hslot hrest hpopc
            have hnilc' : σc' = [] := by
              cases hσc' : σc' with
              | nil => rfl
              | cons b bs =>
                  rw [hσc'] at hrest
                  exact absurd hrest (by simp [stackLe])
            subst hnilc'
            have hpopA' : popA (.anyValue .list) (tc' :: []) = some [] := by
              simpa [popA] using hpop2
            have hw0 : worldLe { w' with σ := [] } { w with σ := [] } :=
              ⟨hη, hΓ, by simp [stackLe], hcovΓ, by simp [stackCov]⟩
            have hanyT : worldLe
                { η := w'.η, Γ := (x, anyT) :: w'.Γ, σ := [] }
                { η := w.η, Γ := (x, anyT) :: w.Γ, σ := [] } :=
              ⟨hη, envLe_cons hΓ (slotLe_refl _), by simp [stackLe],
                envCov_cons hcovΓ (tyCov_refl _ _), by simp [stackCov]⟩
            have hpoint : ∀ (b a : VTy), atomCov w'.η b a →
                specLe
                  (match b with
                   | .isValue (.listV vs) =>
                       checkForList sigs r
                         { η := w'.η, Γ := w'.Γ, σ := [] } x body rest vs
                   | .anyValue .list =>
                       mergeTC (checkSeq sigs r { η := w'.η, Γ := w'.Γ, σ := [] } rest)
                         (checkLoopIter sigs r
                           { η := w'.η, Γ := (x, anyT) :: w'.Γ, σ := [] }
                           (x :: instrsWrites body) body rest (.kForStart x body)
                           ((x :: instrsWrites body).length * 16 + 8))
                   | _ => .reject (.kForStart x body) "for-each over a non-list")
                  (match a with
                   | .isValue (.listV vs) =>
                       checkForList sigs r
                         { η := w.η, Γ := w.Γ, σ := [] } x body rest vs
                   | .anyValue .list =>
                       mergeTC (checkSeq sigs r { η := w.η, Γ := w.Γ, σ := [] } rest)
                         (checkLoopIter sigs r
                           { η := w.η, Γ := (x, anyT) :: w.Γ, σ := [] }
                           (x :: instrsWrites body) body rest (.kForStart x body)
                           ((x :: instrsWrites body).length * 16 + 8))
                   | _ => .reject (.kForStart x body) "for-each over a non-list") := by
              intro b a hac
              cases a with
              | isValue vv =>
                  cases vv with
                  | listV vs =>
                      have hm := atomCov_tmoves hac
                      have hlist : b = VTy.isValue (JSValue.listV vs) := by
                        cases b with
                        | isValue vv' =>
                            cases vv' with
                            | listV vs' =>
                                simp only [tmovesV, beq_iff_eq] at hm
                                exact congrArg VTy.isValue hm
                            | undefined | null | boolean _ | number _ | str _
                            | obj _ | descV _ | compl _ _ =>
                                exact absurd hm (by simp [tmovesV])
                        | complN _ | complT | anyValue _ | desc _ | notPresent =>
                            exact absurd hm (by simp [tmovesV])
                      subst hlist
                      exact ih3 vs hsc _ hw0
                  | undefined | null | boolean _ | number _ | str _
                  | obj _ | descV _ | compl _ _ => exact trivial
              | anyValue cc =>
                  cases cc with
                  | list =>
                      cases b with
                      | isValue vv' =>
                          cases vv' with
                          | listV vs' =>
                              -- the MIXED atom: the concrete simulation
                              -- must refine the while-trick at the class.
                              -- THE composition blocker (issue: for-each SR).
                              sorry
                          | undefined | null | boolean _ | number _ | str _
                          | obj _ | descV _ | compl _ _ =>
                              exact absurd (atomCov_tmoves hac)
                                (by simp [tmovesV, tagOf])
                      | anyValue cc' =>
                          cases cc' with
                          | list =>
                              -- THE DESIGN-FUEL LIFT: the motive2 is the
                              -- relaxed specLeR (the strict loop motive is
                              -- FALSE at universal fuel — see
                              -- StrictMotiveCounterexample), so ih1 gives
                              -- specLeR. The kForStart-merge needs the STRICT
                              -- specLe at the DESIGN fuel.
                              --
                              -- NOTE (the escape decomposition, case58's
                              -- structure): the loop's monotonicity case
                              -- (case58) ALREADY discharges the non-fuel
                              -- escape modes internally — the body-reject
                              -- contradicts the strict body-IH (False.elim
                              -- on hib), the stacks-mode via
                              -- worldsStacksEmpty_cov, the rest-at-join via
                              -- loopJoin_worldLe + the rest's strict IH.
                              -- The ONLY escape source is the FUEL: the
                              -- refined's join legitimately taking more
                              -- rounds than the fuel allows.
                              --
                              -- THE FUEL BRIDGE IS NOW PROVEN (conditional):
                              -- LoopFuel's loop_no_stab_reject_pairGen —
                              -- under the same-gen sourcing, the binding
                              -- Nodup, and hmsgB/hmsgT, the loop at fuel
                              -- ≥ 2 NEVER rejects with the stabilization
                              -- message (the base: the round-1's stability
                              -- FORCED by envStable_two_round; the step:
                              -- the IH at the joined world). The design
                              -- fuel (16|W|+8 ≥ 2) dominates.
                              --
                              -- THE REMAINING ASSEMBLY (the interface
                              -- design): the ih1's escape-form (∃ s w,
                              -- B' = reject s w) doesn't carry the
                              -- message, so the wrapper can't be applied
                              -- through it directly; and the OTHER
                              -- reject-modes (the body's/rest's at the
                              -- anyT/joined pairs) need the coverage
                              -- that the kForStart's induction doesn't
                              -- hand this arm. The fix: the
                              -- motive-conjunction — the motive2
                              -- strengthened to also carry the body's
                              -- (and rest's) strict monotonicity (case58
                              -- has the body's IH internally as hib and
                              -- can output the conjunction). Then:
                              -- specLe_merge (ih2 …) (the mode analysis
                              -- closing every reject-mode) finishes.
                              sorry
                          | undef | null | bool | num | str | obj _ | desc =>
                              exact absurd (atomCov_tmoves hac) (by simp [tmovesV])
                      | complN _ | complT | desc _ | notPresent =>
                          exact absurd (atomCov_tmoves hac) (by simp [tmovesV])
                  | undef | null | bool | num | str | obj _ | desc =>
                      exact trivial
              | complN _ | complT | desc _ | notPresent => exact trivial
            simp only [checkSeq]
            rw [hσs, hσs', hpopc, hpopA']
            dsimp only
            cases hcoarse : tc.foldl (fun accA a => mergeTC accA
                (match a with
                 | .isValue (.listV vs) =>
                     checkForList sigs r
                       { η := w.η, Γ := w.Γ, σ := [] } x body rest vs
                 | .anyValue .list =>
                     mergeTC (checkSeq sigs r { η := w.η, Γ := w.Γ, σ := [] } rest)
                       (checkLoopIter sigs r
                         { η := w.η, Γ := (x, anyT) :: w.Γ, σ := [] }
                         (x :: instrsWrites body) body rest (.kForStart x body)
                         ((x :: instrsWrites body).length * 16 + 8))
                 | _ => .reject (.kForStart x body) "for-each over a non-list")) vacOk with
            | reject s why => exact specLe_reject _
            | flows fr =>
                obtain ⟨fr', hfr', hcovf⟩ :=
                  fold_specLe_vac (R := atomCov w'.η) tc tc' fr hcovt hpoint hcoarse
                have hrew : specLe
                    (List.foldl (fun accA a =>
                      mergeTC accA
                        (match a with
                         | .isValue (.listV vs) =>
                             checkForList sigs r
                               { η := w'.η, Γ := w'.Γ, σ := [] } x body rest vs
                         | .anyValue .list =>
                             mergeTC (checkSeq sigs r
                               { η := w'.η, Γ := w'.Γ, σ := [] } rest)
                               (checkLoopIter sigs r
                                 { η := w'.η, Γ := (x, anyT) :: w'.Γ, σ := [] }
                                 (x :: instrsWrites body) body rest
                                 (.kForStart x body)
                                 ((x :: instrsWrites body).length * 16 + 8))
                         | _ => .reject (.kForStart x body)
                             "for-each over a non-list")) vacOk tc')
                    (TCResult.flows fr) := by
                  rw [hfr']
                  exact hcovf
                exact hrew

  case case49 =>
    rename_i sigs r w x body rest hpop hσ
    intro w' h
    simp only [checkSeq, hσ, popA, popTy]
    exact trivial
  case case50 =>
    rename_i sigs r w x body rest hd tl hpop
    intro w' h
    simp only [checkSeq, hpop]
    exact trivial
  case case51 =>
    rename_i sigs r w x elems body rest ih
    intro w' hw
    simp only [checkSeq]
    exact ih hsc w' hw
  case case52 =>
    rename_i sigs r w rest hσ
    intro w' hw
    simp only [checkSeq, hσ]
    exact trivial
  case case53 =>
    rename_i sigs r w rest ts σ' hσ ih1
    intro w' hw
    obtain ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩ := hw
    have hworld : worldLe w' w := ⟨hη, hΓ, hσle, hcovΓ, hcovσ⟩
    rw [hσ] at hσle
    rw [hσ] at hcovσ
    cases hσ' : w'.σ with
    | nil => rw [hσ'] at hσle; cases hσle
    | cons t' σ'' =>
        rw [hσ'] at hσle
        rw [hσ'] at hcovσ
        obtain ⟨hslot, hσ''le⟩ := hσle
        obtain ⟨-, hcovσ''⟩ := hcovσ
        have hbr : worldLe { w' with σ := σ'' } { w with σ := σ' } :=
          ⟨hη, hΓ, hσ''le, hcovΓ, hcovσ''⟩
        have hpt : specLe (checkSeq sigs r { w' with σ := σ'' } rest)
            (checkSeq sigs r { w with σ := σ' } rest) := ih1 hsc _ hbr
        have hmate : ∀ b ∈ t', ∃ a ∈ ts, tmovesV b a = Bool.true :=
          tyLe_cov_atoms hslot.1
        cases hc : ts.foldl
            (fun acc a => mergeTC acc (assertVerdict sigs r rest σ' w a)) vacOk with
        | reject s why =>
            simp only [checkSeq, hσ, hσ']
            change specLe
              (t'.foldl (fun acc a =>
                mergeTC acc (assertVerdict sigs r rest σ'' w' a)) vacOk)
              (ts.foldl (fun acc a =>
                mergeTC acc (assertVerdict sigs r rest σ' w a)) vacOk)
            rw [hc]
            exact trivial
        | flows fr =>
            obtain ⟨fr', hfr', hcov⟩ :=
              fold_specLe_vac (J := fun a => assertVerdict sigs r rest σ' w a)
                (J' := fun a => assertVerdict sigs r rest σ'' w' a)
                (R := fun b a => tmovesV b a = Bool.true)
                ts t' fr hmate
                (fun b a hba => assertVerdict_spec sigs r rest hpt hba) hc
            simp only [checkSeq, hσ, hσ']
            change specLe
              (t'.foldl (fun acc a =>
                mergeTC acc (assertVerdict sigs r rest σ'' w' a)) vacOk)
              (ts.foldl (fun acc a =>
                mergeTC acc (assertVerdict sigs r rest σ' w a)) vacOk)
            rw [hfr', hc]
            exact hcov
  case case54 =>
    intro w' h
    rename_i d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 hstep
    rw [checkSeq]
    rw [checkSeq]
    rw [hstep]
    all_goals first
      | exact trivial
      | exact d1 | exact d2 | exact d3 | exact d4 | exact d5 | exact d6 | exact d7 | exact d8 | exact d9 | exact d10 | exact d11 | exact d12 | exact d13 | exact d14 | exact d15 | exact d16 | exact d17 | exact d18 | exact d19 | exact d20 | exact d21 | exact d22 | exact d23 | exact d24 | exact d25 | exact d26 | exact d27
  case case55 =>
    rename_i sigs r w i rest e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 ws hstep ih1
    intro w' h
    obtain ⟨ws', hstep', hcov⟩ := step1_cov sigs i w' w h ws hstep
    have hne : ws ≠ [] → ws' ≠ [] := by
      intro _
      exact step1_some_ne sigs i w' ws' hstep'
    have hpoint : ∀ u' u, worldLe u' u →
        specLe (checkSeq sigs r u' rest) (checkSeq sigs r u rest) :=
      fun u' u hu => ih1 u hsc u' hu
    rw [checkSeq]
    rw [checkSeq]
    rw [hstep]
    rw [hstep']
    refine fork_specLe hcov hne hpoint
    all_goals first
      | exact trivial
      | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | exact e7 | exact e8 | exact e9 | exact e10 | exact e11 | exact e12 | exact e13 | exact e14 | exact e15 | exact e16 | exact e17 | exact e18 | exact e19 | exact e20 | exact e21 | exact e22 | exact e23 | exact e24 | exact e25 | exact e26 | exact e27
  case case56 =>
    intro hsc w' hw
    simp only [checkLoopIter]
    exact trivial
  case case57 =>
    intro hsc w' hw
    rename_i sigs r w writes body rest site fuel site' why hbody ih1
    simp only [checkLoopIter, hbody]
    exact trivial
  case case58 =>
    rename_i sigs r w writes body rest site fuel fb hbody hstacks Γ' hstable
      fr hrest ih2 ih1
    intro hsc w' hw
    have hib := ih2 hsc w' hw
    rw [hbody] at hib
    cases hb' : checkSeq sigs r w' body with
    | reject s why => exact False.elim (by rw [hb'] at hib; exact hib)
    | flows fb' =>
        have hfib : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls, worldLe v' u := by
          rw [hb'] at hib
          exact hib
        have hneu' : worldsStacksEmpty fb'.falls = true :=
          worldsStacksEmpty_cov hfib hstacks
        have heta : ∀ v' ∈ fb'.falls, v'.η = w'.η := fun v' hv' =>
          checkSeq_falls_eta sigs r w' body v'
            (by rw [hb']; exact hv')
        have hcovj : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls,
            envCov w.η v'.Γ u.Γ := fun v' hv' => by
          obtain ⟨u, hu, hle⟩ := hfib v' hv'
          exact ⟨u, hu, ((heta v' hv').trans hw.1) ▸ hle.2.2.2.1⟩
        have hΓeq : loopJoinEnv w'.η w'.Γ fb'.falls writes
            = loopJoinEnv w.η w'.Γ fb'.falls writes :=
          congrArg (fun η => loopJoinEnv η w'.Γ fb'.falls writes) hw.1
        have hwj : worldLe
            { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes }
            { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } := by
          have hj := loopJoin_worldLe (η := w.η) (xs := writes) hw hw.1 hcovj
          exact hΓeq ▸ hj
        have hit := ih1 hsc _ hwj
        rw [hrest] at hit
        have hst : envStable (loopJoinEnv w.η w.Γ fb.falls writes) w.Γ = true :=
          hstable
        have hr : checkSeq sigs r
            { η := w.η, Γ := loopJoinEnv w.η w.Γ fb.falls writes, σ := w.σ } rest
            = TCResult.flows fr := hrest
        simp only [checkLoopIter, hbody, hb', hstacks, hneu', hst, hr, ite_true]
        by_cases hst' : envStable
            (loopJoinEnv w'.η w'.Γ fb'.falls writes) w'.Γ = true
        · rw [if_pos hst']
          cases ht' : checkSeq sigs r
              { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } rest with
          | reject s why =>
              exact False.elim (by rw [ht'] at hit; exact hit)
          | flows fr' =>
              rw [ht'] at hit
              exact Or.inr hit
        · rw [if_neg hst']
          -- THE FUEL DOMINATION (IterBelowExit's instance) — PROVEN:
          -- iter_below_exit. The motive2 is the RELAXED specLeR (the
          -- strict loop motive is FALSE at universal fuel: the
          -- refined's join legitimately takes more rounds, and its
          -- fuel-exhaustion reject is a correct more-precise verdict
          -- — the escape). The rounds stay below the stable join
          -- (loopJoin_worldLe + the stable lookup-congruence), so the
          -- fuel-induction closes; the refined's round-world is
          -- dominated by the coarse's EXIT verdict.
          have hwprem : worldLe
              { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } w := by
            refine worldLe_lookupCongr
              (w2 := { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes }) (w3 := w)
              (fun x => envStable_lookup_eq
                (loopJoinEnv w.η w.Γ fb.falls writes) w.Γ hstable x) rfl rfl hwj
          have hib := iter_below_exit sigs r writes body rest site w fb hbody
            hstable
            (fun w'' hw'' => ih2 hsc w'' hw'')
            (fun w'' hw'' => ih1 hsc w'' hw'')
            fuel { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } hwprem
          have hr2 : checkSeq sigs r
              { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } rest
              = TCResult.flows fr := hrest
          rw [hr2] at hib
          exact hib
  case case59 =>
    intro hsc w' hw
    rename_i sigs r w writes body rest site fuel fb hbody hstacks Γ' hstable
      hrest ih2 ih1
    have hst : envStable (loopJoinEnv w.η w.Γ fb.falls writes) w.Γ = true := hstable
    simp only [checkLoopIter, hbody, hstacks, hst]
    cases hr : checkSeq sigs r
        { η := w.η, Γ := loopJoinEnv w.η w.Γ fb.falls writes, σ := w.σ } rest with
    | flows fr => exact absurd hr (hrest fr)
    | reject s why => exact trivial
  case case60 =>
    rename_i sigs r w writes body rest site fuel fb hbody hstacks Γ' hnot
      ih2 ih1
    intro hsc w' hw
    have hib := ih2 hsc w' hw
    rw [hbody] at hib
    cases hb' : checkSeq sigs r w' body with
    | reject s why => exact False.elim (by rw [hb'] at hib; exact hib)
    | flows fb' =>
        have hfib : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls, worldLe v' u := by
          rw [hb'] at hib
          exact hib
        have hneu' : worldsStacksEmpty fb'.falls = true :=
          worldsStacksEmpty_cov hfib hstacks
        have heta : ∀ v' ∈ fb'.falls, v'.η = w'.η := fun v' hv' =>
          checkSeq_falls_eta sigs r w' body v'
            (by rw [hb']; exact hv')
        have hcovj : ∀ v' ∈ fb'.falls, ∃ u ∈ fb.falls,
            envCov w.η v'.Γ u.Γ := fun v' hv' => by
          obtain ⟨u, hu, hle⟩ := hfib v' hv'
          exact ⟨u, hu, ((heta v' hv').trans hw.1) ▸ hle.2.2.2.1⟩
        have hwj : worldLe
            { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes }
            { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } := by
          have hΓeq : loopJoinEnv w'.η w'.Γ fb'.falls writes
              = loopJoinEnv w.η w'.Γ fb'.falls writes :=
            congrArg (fun η => loopJoinEnv η w'.Γ fb'.falls writes) hw.1
          have hj := loopJoin_worldLe (η := w.η) (xs := writes) hw hw.1 hcovj
          exact hΓeq ▸ hj
        simp only [checkLoopIter, hbody, hb', hstacks, hneu']
        rw [if_neg hnot]
        by_cases hst' : envStable
            (loopJoinEnv w'.η w'.Γ fb'.falls writes) w'.Γ = true
        · rw [if_pos hst']
          -- THE FUEL DOMINATION (ExitAboveIter's instance) — via the
          -- CLOSEDNESS: the refined's iteration from its OWN stable
          -- join exits immediately (join_round_closed — the round at
          -- the joined world reproduces the join), so the refined's
          -- exit-map is resCongruent to that iteration; the motive2 IH
          -- at (Wr ≤ Wc) then transfers (specLeR_resCongr_left).
          cases hfuel : fuel with
          | zero =>
              show specLeR
                (match checkSeq sigs r
                    { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } rest with
                 | .flows fr' => .flows
                     { exits := fb'.exits || fr'.exits
                     , throws := fb'.throws || fr'.throws
                     , falls := fr'.falls
                     , assumes := fb'.assumes ++ fr'.assumes }
                 | res => res)
                (checkLoopIter sigs r
                    { w with Γ := loopJoinEnv w.η w.Γ fb.falls writes } writes
                    body rest site 0)
              rw [checkLoopIter]
              exact True.intro
          | succ fuel' =>
              obtain ⟨fbj, hbodyj, hlk⟩ := join_round_closed sigs r w' body writes
                fb' hb' hst'
              have hbodyj' : checkSeq sigs r
                  { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } body
                  = TCResult.flows fbj := hbodyj
              have hcongr' : worldCongr w'
                  { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } :=
                ⟨rfl, rfl, fun x => (envStable_lookup_eq _ _ hst' x).symm⟩
              have hresc := checkSeq_resCongr sigs r w' body
                  { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } hcongr'
              rw [hb', hbodyj'] at hresc
              have hneuj : worldsStacksEmpty fbj.falls = true := by
                rw [← worldsStacksEmpty_congr hresc]
                exact hneu'
              have hstrr : envStable
                  (loopJoinEnv w'.η
                    (loopJoinEnv w'.η w'.Γ fb'.falls writes) fbj.falls writes)
                  (loopJoinEnv w'.η w'.Γ fb'.falls writes) = true :=
                envStable_of_lookupEq hlk
              have hiter : checkLoopIter sigs r
                  { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes }
                  writes body rest site (fuel' + 1)
                  = (match checkSeq sigs r
                      { { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } with
                        Γ := loopJoinEnv w'.η
                            (loopJoinEnv w'.η w'.Γ fb'.falls writes) fbj.falls writes }
                        rest with
                    | .flows fr'' => .flows
                        { exits := fbj.exits || fr''.exits
                        , throws := fbj.throws || fr''.throws
                        , falls := fr''.falls
                        , assumes := fbj.assumes ++ fr''.assumes }
                    | res => res) := by
                simp only [checkLoopIter, hbodyj', hneuj, hstrr, ite_true]
                rfl
              have hcongrr : worldCongr
                  { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes }
                  { { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } with
                    Γ := loopJoinEnv w'.η
                        (loopJoinEnv w'.η w'.Γ fb'.falls writes) fbj.falls writes } :=
                ⟨rfl, rfl, fun x => (hlk x).symm⟩
              have hresc2 := checkSeq_resCongr sigs r
                  { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } rest
                  { { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } with
                    Γ := loopJoinEnv w'.η
                        (loopJoinEnv w'.η w'.Γ fb'.falls writes) fbj.falls writes }
                  hcongrr
              have hib := ih1 hsc
                { w' with Γ := loopJoinEnv w'.η w'.Γ fb'.falls writes } hwj
              rw [hfuel] at hib
              refine specLeR_resCongr_left ?_ hib
              rw [hiter]
              exact exit_map_resCongr hresc2
        · rw [if_neg hst']
          exact ih1 hsc _ hwj
  case case61 =>
    intro hsc w' hw
    rename_i sigs r w writes body rest site fuel fb hflows hneu ih
    simp only [checkLoopIter, hflows, if_neg hneu]
    exact trivial
  case case62 =>
    rename_i sigs r w x body rest ih
    intro hsc w' hw
    simp only [checkForList]
    exact ih hsc w' hw
  case case63 =>
    rename_i sigs r w x body rest v vs' site why hblock ih
    intro hsc w' hw
    simp only [checkForList, hblock]
    exact trivial
  case case64 =>
    rename_i sigs r w x body rest v vs' fb hblock ihblock ihfall
    intro hsc w' hw
    have hbl := ihblock hsc w' hw
    rw [hblock] at hbl
    obtain ⟨fb', hbr, hbcov⟩ := specLe_flows_elim hbl
    simp only [checkForList, hblock, hbr]
    cases hf : fb.falls.foldl (fun acc u =>
      mergeTC acc (checkForList sigs r u x body rest vs')) noFlows with
    | reject s why => exact trivial
    | flows fr =>
        obtain ⟨fr', hfr', hfcov⟩ :=
          fold_specLe fb.falls fb'.falls fr hbcov
            (fun u' u hle => ihfall u hsc u' hle) hf
        rw [hfr']
        exact specLe_flows_intro hfcov
theorem checkSeq_specialize_partial (sigs : SigTable) (r : Ty)
    (w w' : World) (seq : List Instr) (hsc : sigParamsClosed sigs)
    (hle : worldLe w' w) {fb : Flows}
    (h : checkSeq sigs r w seq = TCResult.flows fb)
    (ht : partialTerminal fb = Bool.true) :
    ∃ fb', checkSeq sigs r w' seq = TCResult.flows fb'
      ∧ partialTerminal fb' = Bool.true := by
  have hspec := checkSeq_specialize sigs r w seq hsc w' hle
  rw [h] at hspec
  obtain ⟨fb', h', hcov⟩ := specLe_flows_elim hspec
  refine ⟨fb', h', ?_⟩
  have hf : fb.falls = [] := List.isEmpty_iff.mp (of_decide_eq_true ht)
  have hf' : fb'.falls = [] := by
    match hfl : fb'.falls with
    | [] => rfl
    | v :: vs =>
        have hvm : v ∈ fb'.falls := by
          rw [hfl]
          exact List.mem_cons.mpr (Or.inl rfl)
        obtain ⟨u, hu, -⟩ := hcov v hvm
        rw [hf] at hu
        cases hu
  exact of_decide_eq_true (List.isEmpty_iff.mpr hf')

/- ## THE kRet ARM: the anticipated union becomes the delivered
    singleton. The callee's own kRet acceptance (inverted from its
    CURRENT frameChecks) gives [normalizeAtom η (typeOfV v)] ⊑ complTy retj; the
    caller's union-anticipated judgement then refines to the
    ordinary frameChecks via the terminality corollary. -/

theorem complTy_atomStable {cs : List Pending}
    (hstable : ∀ c ∈ cs, pendingStable c) :
    ∀ a ∈ complTy cs, atomStable a := by
  intro a ha
  simp only [complTy, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨u, hu, hau⟩ := List.mem_flatten.mp ha
    obtain ⟨c, hc, hcu⟩ := List.mem_filterMap.mp hu
    cases c with
    | normal t =>
        have hts : tyStable t := hstable (.normal t) hc
        obtain rfl := Option.some.inj hcu
        obtain ⟨p, hp, hap⟩ := List.mem_map.mp hau
        obtain rfl := hap
        exact hts p hp
    | throw => simp at hcu
  · by_cases hct : complCanThrow cs = Bool.true
    · rw [if_pos hct] at ha
      rcases List.mem_cons.mp ha with ha | ha
      · obtain rfl := ha
        trivial
      · cases ha
    · rw [if_neg hct] at ha
      cases ha

theorem complTy_atomStable_sigCompls {sigs : SigTable} {n : «String»}
    (hsc : sigParamsClosed sigs) :
    ∀ a ∈ complTy (sigCompls sigs n), atomStable a := by
  cases hf : sigFind sigs n with
  | some pr =>
      obtain ⟨ps, retj⟩ := pr
      have hcompls : sigCompls sigs n = retj := sigCompls_of_sigFind hf
      rw [hcompls]
      exact complTy_atomStable ((hsc n ps retj hf).2)
  | none =>
      have hc : sigCompls sigs n = [Pending.throw] := by
        simp only [sigCompls, hf]
      rw [hc]
      intro a ha
      have hct : complCanThrow [Pending.throw] = Bool.true := rfl
      simp only [complTy, List.filterMap, List.flatten_nil,
        List.nil_append, hct, if_true, List.mem_cons, not_false_iff] at ha
      rcases ha with ha | ha
      · obtain rfl := ha
        trivial
      · cases ha

theorem tmoves_singleton_elim {a : VTy} {t : Ty}
    (h : tmoves [a] t = Bool.true) : ∃ b ∈ t, tmovesV a b = Bool.true := by
  have h1 : t.any (fun b => tmovesV a b) = Bool.true := by
    simpa [tmoves] using h
  obtain ⟨b, hb, hmv⟩ := List.any_eq_true.mp h1
  exact ⟨b, hb, hmv⟩

theorem tyCov_singleton_stable {η : HeapCallableTy} {a' : VTy} {t : Ty}
    (hnorm : normalizeAtom η a' = a')
    (hmove : tmoves [a'] t = Bool.true)
    (hstable : ∀ a ∈ t, atomStable a) : tyCov η [a'] t := by
  intro a ha
  simp only [List.mem_singleton] at ha
  obtain rfl := ha
  obtain ⟨b, hb, hmv⟩ := tmoves_singleton_elim hmove
  exact ⟨b, hb, atomCov_of_stable hnorm hmv (hstable b hb)⟩

theorem SR_kRet (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η .kRet s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
    cases fs with
    | nil => exact ⟨η, hpre⟩
    | cons f fs0 =>
        obtain ⟨stmts, env, eval, ret⟩ := f
        simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
        cases eval with
        | nil =>
            -- kRet with an EMPTY eval: the callee's own judgement
            -- read kRet at an empty top slot and rejected, so hpre
            -- is contradictory (the machine's no-push case never
            -- arises in typed states)
            exfalso
            obtain ⟨fb, hchk, -⟩ :=
              frameChecks_elim (f := { stmts := .kRet :: stmts, env := env,
                                       eval := [], ret := ret }) hpre.2.2.2.1.1
            rw [checkSeq] at hchk
            cases hchk
        | cons v eval' =>
            have hval : tmoves [normalizeAtom η (typeOfV v)] (complTy (sigCompls sigs ret))
                = Bool.true := by
              obtain ⟨fb2, hchk2, -⟩ := frameChecks_elim
                (f := { stmts := .kRet :: stmts, env := env,
                        eval := v :: eval', ret := ret }) hpre.2.2.2.1.1
              obtain ⟨t, σ2, hcons, htm⟩ := checkSeq_kRet_elim hchk2
              have hm : [normalizeAtom η (typeOfV v)] :: eval'.map (fun x => [normalizeAtom η (typeOfV x)])
                  = t :: σ2 := hcons
              obtain ⟨rfl, -⟩ := List.cons.inj hm
              simp only [sigRetTy] at htm
              exact htm
            cases fs0 with
            | nil =>
                have hr : complTy (sigCompls sigs ret) = r := hpre.2.2.2.2
                refine ⟨η, ?_⟩
                show tmoves [normalizeAtom η (typeOfV v)] r = Bool.true
                rw [← hr]
                exact hval
            | cons caller fs1 =>
                obtain ⟨cstmts, cenv, ceval, cret⟩ := caller
                refine ⟨η, hpre.1, ⟨?_, hpre.2.1.2.2⟩, ⟨?_, hpre.2.2.1.2.2⟩, ⟨?_, hpre.2.2.2.1.2.2⟩, ?_⟩
                · intro l hl
                  have h1 : l ∈ (locsOf v ++ ceval.flatMap locsOf)
                      ++ List.flatMap locsOf (List.map Prod.snd cenv) := hl
                  rcases List.mem_append.mp h1 with h1 | h1
                  · rcases List.mem_append.mp h1 with h1 | h1
                    · exact hpre.2.1.1 l (List.mem_append.mpr
                        (Or.inl (List.mem_append.mpr (Or.inl h1))))
                    · exact hpre.2.1.2.1 l (List.mem_append.mpr (Or.inl h1))
                  · exact hpre.2.1.2.1 l (List.mem_append.mpr (Or.inr h1))
                · exact hpre.2.2.1.2.1
                · obtain ⟨fb, hchk, hterm⟩ :=
                    frameOkUnder_elim (n := ret)
                      (f := ⟨cstmts, cenv, ceval, cret⟩) hpre.2.2.2.1.2.1
                  have hcov : tyCov η [normalizeAtom η (typeOfV v)]
                      (complTy (sigCompls sigs ret)) :=
                    tyCov_singleton_stable
                      (normalizeAtom_idem η (typeOfV v)) hval
                      (complTy_atomStable_sigCompls hsc)
                  have hslot : slotLe [normalizeAtom η (typeOfV v)]
                      (complTy (sigCompls sigs ret)) :=
                    ⟨tyLe_of_atom_cov (fun a' ha' => by
                        obtain ⟨b, hb, hac⟩ := hcov a' ha'
                        exact ⟨b, hb, atomCov_tmoves hac⟩),
                      fun _ => by simp⟩
                  have hw : worldLe
                      { η := η, Γ := envTyOf η cenv, σ := [normalizeAtom η (typeOfV v)] :: ceval.map (fun x => [normalizeAtom η (typeOfV x)]) }
                      { η := η, Γ := envTyOf η cenv, σ := complTy (sigCompls sigs ret)
                          :: ceval.map (fun x => [normalizeAtom η (typeOfV x)]) } :=
                    ⟨rfl, envLe_refl _,
                      stackLe_cons_intro hslot (stackLe_refl _),
                      envCov_refl _ _,
                      stackCov_cons_intro hcov (stackCov_refl _ _)⟩
                  obtain ⟨fb', h', ht'⟩ :=
                    checkSeq_specialize_partial sigs (sigRetTy sigs cret)
                      _ _ cstmts hsc hw hchk hterm
                  have hgoal : (match checkSeq sigs (sigRetTy sigs cret)
                      { η := η, Γ := envTyOf η cenv, σ := [normalizeAtom η (typeOfV v)] :: ceval.map (fun x => [normalizeAtom η (typeOfV x)]) }
                      cstmts with
                    | TCResult.flows fb => partialTerminal fb = Bool.true
                    | x => False) := by
                    rw [h']
                    exact ht'
                  exact hgoal
                · have h1 : machineRet sigs
                      (⟨.kRet :: stmts, env, v :: eval', ret⟩
                        :: ⟨cstmts, cenv, ceval, cret⟩ :: fs1)
                      = machineRet sigs (⟨cstmts, cenv, ceval, cret⟩ :: fs1) :=
                    machineRet_cons_cons
                  have h2 : machineRet sigs (⟨cstmts, cenv, v :: ceval, cret⟩ :: fs1)
                      = machineRet sigs (⟨cstmts, cenv, ceval, cret⟩ :: fs1) :=
                    machineRet_cons_congr rfl
                  exact h2.trans (h1.symm.trans hpre.2.2.2.2)

theorem frameTyped_kEval_nat {sigs : SigTable} {r : Ty} {n : Nat} {rest : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kEval (.nat n) :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .number (↑n : Int) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [checkSeq_kEval_nat] at h
  exact h

theorem SR_kEval_nat (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (n : Nat) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.nat n)) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n' => exact ⟨η, hpre⟩
  | fell fs heap nl n' => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
            (i := .kEval (.nat n)) (v := .number (↑n : Int))
            (by simp [locsOf]) hpre.2.1 hpre.2.2.1
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_nat hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem frameTyped_kEval_nv {sigs : SigTable} {r : Ty} {x : «String»} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kEval (.nv x) :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [checkSeq_kEval_nv hΓ] at h
  exact h

theorem meetTy_typeOfV_notPresent (η : HeapCallableTy) (v : JSValue) :
    meetTy [normalizeAtom η (typeOfV v)] [.notPresent] = [] := by
  cases v with
  | compl b w =>
      cases b <;> simp [typeOfV, normalizeAtom, meetTy, meetAtom]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ | descV _ =>
      simp [typeOfV, normalizeAtom, meetTy, meetAtom]

theorem removeTy_typeOfV_notPresent (η : HeapCallableTy) (v : JSValue) :
    removeTy [normalizeAtom η (typeOfV v)] [.notPresent] = [normalizeAtom η (typeOfV v)] := by
  cases v with
  | compl b w =>
      cases b <;> simp [typeOfV, normalizeAtom, removeTy, removeAtom, tmovesV,
        isBoolClass, isBoolSing]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ | descV _ =>
      simp [typeOfV, normalizeAtom, removeTy, removeAtom, tmovesV, isBoolClass, isBoolSing]

theorem envLe_shadow_same {Γ : TyEnv} {x : «String»} {t : Ty}
    (h : tyLookup Γ x = some t) : envLe Γ ((x, t) :: Γ) := by
  refine ⟨fun y => ?_, fun y s' hs' => ?_, fun y s hs hne => ?_⟩
  all_goals
    by_cases hxy : x = y <;> simp_all [tyLookup, tyLe] <;>
      first
        | exact tmoves_refl _
        | (intro a ha; exact ⟨a, ha, tmovesV_refl a⟩)

theorem envCov_shadow_same {η : HeapCallableTy} {Γ : TyEnv} {x : «String»} {t : Ty}
    (h : tyLookup Γ x = some t) : envCov η Γ ((x, t) :: Γ) := by
  intro y s' hs'
  by_cases hxy : x = y
  · subst hxy
    have hs'e : s' = t := Option.some.inj (hs'.symm.trans h)
    subst hs'e
    exact ⟨s', by simp [tyLookup], tyCov_refl η s'⟩
  · exact ⟨s', by
      simp only [tyLookup, if_neg (fun he => hxy (beq_iff_eq.mp he))]
      exact hs', tyCov_refl η s'⟩

theorem frameTyped_kEval_varNotPresent_absent {sigs : SigTable} {r : Ty}
    {x : «String»} {rest : List Instr} {env : Env} {eval : List JSValue}
    {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = none)
    (h : frameTyped sigs η r ⟨.kEval (.varNotPresent x) :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean Bool.true :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  simp only [checkSeq, hΓ] at h
  exact h

theorem frameTyped_kEval_varNotPresent_present {sigs : SigTable} {r : Ty}
    {x : «String»} {v : JSValue} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kEval (.varNotPresent x) :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean Bool.false :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hstep : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      (.kEval (.varNotPresent x) :: rest)
      = checkSeq sigs r
        { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean Bool.false)] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest := by
    simp [checkSeq, hΓ, split1, meetTy_typeOfV_notPresent,
      removeTy_typeOfV_notPresent, forkTC, mergeTC_noFlows, normalizeAtom]
  rw [hstep] at h
  have hres : ∃ fb, checkSeq sigs r
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean Bool.false)] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      rest = TCResult.flows fb ∧ partialTerminal fb = Bool.true := by
    cases hres : checkSeq sigs r
        { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean Bool.false)] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest with
    | flows fb => exact ⟨fb, rfl, by rw [hres] at h; exact h⟩
    | reject s why => rw [hres] at h; exact h.elim
  obtain ⟨fb, hchk, hterm⟩ := hres
  have hle : worldLe
      { η := η, Γ := envTyOf η env, σ := [.isValue (.boolean Bool.false)] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean Bool.false)] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) } :=
    ⟨rfl, envLe_shadow_same hΓ,
      stackLe_cons_intro (slotLe_refl _) (stackLe_refl _),
      envCov_shadow_same hΓ,
      stackCov_cons_intro (tyCov_refl _ _) (stackCov_refl _ _)⟩
  obtain ⟨fb', hchk', hterm'⟩ :=
    checkSeq_specialize_partial sigs r _ _ rest hsc hle hchk hterm
  simp only [typeOfV, normalizeAtom] at hchk' ⊢
  rw [hchk']
  exact hterm'

theorem SR_kEval_varNotPresent (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.varNotPresent x)) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              simp only [fstep, hl]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kEval (.varNotPresent x)) (v := .boolean Bool.true)
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_varNotPresent_absent hΓ
                hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kEval (.varNotPresent x)) (v := .boolean Bool.false)
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_varNotPresent_present (hsc := hsc) hΓ
                  hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem frameTyped_kEval_nv_reject_unbound {sigs : SigTable} {r : Ty} {x : «String»}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hx : lookup env x = none) :
    frameTyped sigs η r ⟨.kEval (.nv x) :: rest, env, eval, ret⟩ = False := by
  have hΓ : tyLookup (envTyOf η env) x = none := by
    have hbridge := envTyOf_lookup η env x
    simp only [hx, Option.map_none] at hbridge
    exact hbridge.symm
  simp only [frameTyped, frameWorld]
  simp only [checkSeq, typeOfE, hΓ]

theorem SR_kEval_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.nv x)) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kEval (.nv x) :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kEval_nv_reject_unbound hl] at h1
              exact h1.elim
          | some v =>
              simp only [fstep, hl]
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push
                (i := .kEval (.nv x)) (v := v)
                (fun l hlv => hpre.2.1.1 l (List.mem_append.mpr
                  (Or.inr (List.mem_flatMap.mpr ⟨v, lookup_mem_snd hl, hlv⟩))))
                hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_nv hΓ hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem frameTyped_kTest_normal {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kTest :: rest, env, .compl Bool.false v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean Bool.false :: .compl Bool.false v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hn : normalizeAtom η (typeOfV (JSValue.compl Bool.false v))
      = VTy.complN (normalizeAtom η (typeOfV v)) := rfl
  rw [hn] at h ⊢
  rw [checkSeq_kTest_normal (p := normalizeAtom η (typeOfV v)) rfl] at h
  exact h

theorem frameTyped_kTest_throw {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kTest :: rest, env, .compl Bool.true v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean Bool.true :: .compl Bool.true v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [checkSeq_kTest_throw rfl] at h
  exact h

theorem frameTyped_kTest_reject_nil {sigs : SigTable} {r : Ty}
    {rest : List Instr} {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kTest :: rest, env, [], ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1]

theorem frameTyped_kTest_reject {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hv : ∀ b w, v ≠ JSValue.compl b w) :
    frameTyped sigs η r ⟨.kTest :: rest, env, v :: eval, ret⟩ = False := by
  cases v with
  | compl b w => exact absurd rfl (hv b w)
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ | descV _ =>
      simp [frameTyped, frameWorld, checkSeq, step1, complOnly, typeOfV, normalizeAtom]

theorem SR_kTest (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η .kTest s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTest :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kTest_reject_nil] at h1
              exact h1.elim
          | cons v eval' =>
              by_cases hv : ∃ b w, v = JSValue.compl b w
              · rcases hv with ⟨b, w, rfl⟩
                cases b
                · obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                    (i := .kTest) (v := .boolean Bool.false)
                    (eval := .compl Bool.false w :: eval')
                    (by simp [locsOf]) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTest_normal (r := sigRetTy sigs ret) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
                · obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                    (i := .kTest) (v := .boolean Bool.true)
                    (eval := .compl Bool.true w :: eval')
                    (by simp [locsOf]) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTest_throw (r := sigRetTy sigs ret) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              · exfalso
                have h1 : frameTyped sigs η (sigRetTy sigs ret)
                    ⟨.kTest :: stmts, env, v :: eval', ret⟩ := hpre.2.2.2.1.1
                rw [frameTyped_kTest_reject (v := v) (by
                  intro b w h
                  exact hv ⟨b, w, h⟩)] at h1
                exact h1.elim

theorem frameTyped_kUnwrap {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kUnwrap :: rest, env, .compl Bool.false v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hn : normalizeAtom η (typeOfV (JSValue.compl Bool.false v))
      = VTy.complN (normalizeAtom η (typeOfV v)) := rfl
  rw [hn] at h
  rw [checkSeq_kUnwrap (p := normalizeAtom η (typeOfV v)) rfl] at h
  exact h

theorem frameTyped_kUnwrap_reject_nil {sigs : SigTable} {r : Ty}
    {rest : List Instr} {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kUnwrap :: rest, env, [], ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1]

theorem frameTyped_kUnwrap_reject {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hv : ∀ w, v ≠ JSValue.compl Bool.false w) :
    frameTyped sigs η r ⟨.kUnwrap :: rest, env, v :: eval, ret⟩ = False := by
  cases v with
  | compl b w =>
      cases b
      · exact absurd rfl (hv w)
      · simp [frameTyped, frameWorld, checkSeq, step1, unwrapSlot, typeOfV, normalizeAtom]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ | descV _ =>
      simp [frameTyped, frameWorld, checkSeq, step1, unwrapSlot, typeOfV, normalizeAtom]

theorem SR_kUnwrap (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η .kUnwrap s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kUnwrap :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kUnwrap_reject_nil] at h1
              exact h1.elim
          | cons v eval' =>
              by_cases hv : ∃ w, v = JSValue.compl Bool.false w
              · rcases hv with ⟨w, rfl⟩
                obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                  (v := w) (w := .compl Bool.false w)
                  (locsOf_compl Bool.false w).symm hpre.2.1 hpre.2.2.1
                refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kUnwrap (r := sigRetTy sigs ret) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                rw [machineRet_head_swap]
                exact hpre.2.2.2.2
              · exfalso
                have h1 : frameTyped sigs η (sigRetTy sigs ret)
                    ⟨.kUnwrap :: stmts, env, v :: eval', ret⟩ := hpre.2.2.2.1.1
                rw [frameTyped_kUnwrap_reject (v := v) (by
                  intro w h
                  exact hv ⟨w, h⟩)] at h1
                exact h1.elim

theorem frameTyped_pThrowC {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kPrim1 .pThrowC :: rest, env, v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .compl Bool.true v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [checkSeq_pThrowC_slot rfl] at h
  exact h

theorem frameTyped_pThrowC_reject_nil {sigs : SigTable} {r : Ty}
    {rest : List Instr} {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kPrim1 .pThrowC :: rest, env, [], ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1]

theorem SR_kPrim1_pThrowC (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kPrim1 .pThrowC) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kPrim1 .pThrowC :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_pThrowC_reject_nil] at h1
              exact h1.elim
          | cons v eval' =>
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                (v := .compl Bool.true v) (w := v)
                (locsOf_compl Bool.true v) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pThrowC hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem frameTyped_pWrapC_bare {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hbar : isBareVTy (typeOfV v) = Bool.true)
    (h : frameTyped sigs η r ⟨.kPrim1 .pWrapC :: rest, env, v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .compl Bool.false v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [checkSeq_pWrapC_slot rfl
    (by rw [isBareVTy_normalizeAtom]; exact hbar)] at h
  exact h

theorem frameTyped_pWrapC_compl {sigs : SigTable} {r : Ty} {b : Bool} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (h : frameTyped sigs η r ⟨.kPrim1 .pWrapC :: rest, env, .compl b v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .compl b v :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  cases b <;> simp [checkSeq, step1, complOnly, typeOfV, forkTC, mergeTC_noFlows, normalizeAtom] at h ⊢ <;> exact h

theorem frameTyped_pWrapC_reject_nil {sigs : SigTable} {r : Ty}
    {rest : List Instr} {env : Env} {ret : «String»} :
    frameTyped sigs η r ⟨.kPrim1 .pWrapC :: rest, env, [], ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1]

theorem SR_kPrim1_pWrapC (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kPrim1 .pWrapC) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kPrim1 .pWrapC :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_pWrapC_reject_nil] at h1
              exact h1.elim
          | cons v eval' =>
              cases v with
              | compl b w =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl b w) (w := .compl b w) rfl hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_compl (r := sigRetTy sigs ret) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | undefined =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false JSValue.undefined) (w := JSValue.undefined)
                    (locsOf_compl Bool.false JSValue.undefined) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.undefined) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | null =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false JSValue.null) (w := JSValue.null)
                    (locsOf_compl Bool.false JSValue.null) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.null) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | boolean b =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false (JSValue.boolean b)) (w := JSValue.boolean b)
                    (locsOf_compl Bool.false (JSValue.boolean b)) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.boolean b) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | number n =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false (JSValue.number n)) (w := JSValue.number n)
                    (locsOf_compl Bool.false (JSValue.number n)) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.number n) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | str s =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false (JSValue.str s)) (w := JSValue.str s)
                    (locsOf_compl Bool.false (JSValue.str s)) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.str s) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | obj a =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false (JSValue.obj a)) (w := JSValue.obj a)
                    (locsOf_compl Bool.false (JSValue.obj a)) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.obj a) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | listV xs =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false (JSValue.listV xs)) (w := JSValue.listV xs)
                    (locsOf_compl Bool.false (JSValue.listV xs)) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.listV xs) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
              | descV d =>
                  obtain ⟨hhk, hwf⟩ := heapOk_framesWf_swap_head
                    (v := .compl Bool.false (JSValue.descV d)) (w := JSValue.descV d)
                    (locsOf_compl Bool.false (JSValue.descV d)) hpre.2.1 hpre.2.2.1
                  refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_pWrapC_bare (v := JSValue.descV d) (by simp [isBareVTy, typeOfV, normalizeAtom]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2
/-- ## kMkList / kNewSlot: value-pushing arms. The checker pushes
    the CLASS atom (anyValue list / obj) and typeOfV of the machine's
    pushed value IS that atom - the transfer is direct. -/

theorem popTyN_append_anyT : ∀ (l₁ l₂ : List Ty),
    popTyN l₁.length anyT (l₁ ++ l₂)
      = if l₁.all (fun t => tmoves t anyT) then some l₂ else none := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp [popTyN]
  | cons t ts ih =>
      intro l₂
      cases ht : tmoves t anyT with
      | false =>
          have hall : (t :: ts).all (fun t => tmoves t anyT) = Bool.false := by
            simp only [List.all_cons, ht, Bool.false_and]
          simp [popTyN, popTy, ht, hall]
      | true =>
          have hall : (t :: ts).all (fun t => tmoves t anyT)
              = ts.all (fun t => tmoves t anyT) := by
            simp only [List.all_cons, ht, Bool.true_and]
          simp only [popTyN, List.length_cons, popTy, List.cons_append, ht,
            if_true, hall]
          exact ih l₂

/-- The n-indexed form (safe as a simp argument: no length
    back-rewriting). -/
theorem popTyN_anyT_append {n : Nat} {l₁ l₂ : List Ty} (hlen : l₁.length = n) :
    popTyN n anyT (l₁ ++ l₂)
      = if l₁.all (fun t => tmoves t anyT) then some l₂ else none := by
  subst hlen
  exact popTyN_append_anyT l₁ l₂

theorem popTyN_anyT_short : ∀ (n : Nat) (l : List Ty),
    l.length < n → popTyN n anyT l = none := by
  intro n
  induction n with
  | zero => intro l h; omega
  | succ k ih =>
      intro l h
      cases l with
      | nil => simp [popTyN, popTy]
      | cons t l' =>
          cases ht : tmoves t anyT with
          | false => simp [popTyN, popTy, ht]
          | true =>
              simp only [popTyN, List.length_cons, popTy, ht, if_true,
                List.cons_append]
              exact ih l' (by simp only [List.length_cons] at h; omega)

theorem checkSeq_kMkList {sigs : SigTable} {r : Ty} {W : World}
    {ts σ' : List Ty} {rest : List Instr}
    (hσ : W.σ = ts ++ σ')
    (hall : ts.all (fun t => tmoves t anyT) = Bool.true) :
    checkSeq sigs r W (.kMkList ts.length :: rest)
      = checkSeq sigs r { W with σ := [.anyValue .list] :: σ' } rest := by
  simp only [checkSeq, step1, hσ, popTyN_append_anyT, hall, reduceIte,
    Option.bind, Option.some.injEq, forkTC, List.foldl, mergeTC_noFlows]

/-- The generic value-push refinement: the machine pushes the
    CONCRETE singleton [normalizeAtom η (typeOfV v)] below the CLASS atom the checker
    pushed; specialization carries terminality (the kRet pattern). -/
theorem frameTyped_pushRefine {sigs : SigTable} {r : Ty} {v : JSValue}
    {rest : List Instr} {env : Env} {eval' : List JSValue} {ret : «String»}
    {T : Ty} (hsc : sigParamsClosed sigs)
    (hslot : slotLe [normalizeAtom η (typeOfV v)] T)
    (hcov : tyCov η [normalizeAtom η (typeOfV v)] T)
    (h : (match checkSeq sigs r
        { η := η, Γ := envTyOf η env, σ := T :: eval'.map (fun x => [normalizeAtom η (typeOfV x)]) }
        rest with
      | .flows fb => partialTerminal fb = Bool.true
      | x => False)) :
    (match checkSeq sigs r
        { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV v)] :: eval'.map (fun x => [normalizeAtom η (typeOfV x)]) }
        rest with
      | .flows fb => partialTerminal fb = Bool.true
      | x => False) := by
  have hres : ∃ fb, checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := T :: eval'.map (fun x => [normalizeAtom η (typeOfV x)]) }
      rest = TCResult.flows fb ∧ partialTerminal fb = Bool.true := by
    cases hres : checkSeq sigs r
        { η := η, Γ := envTyOf η env, σ := T :: eval'.map (fun x => [normalizeAtom η (typeOfV x)]) }
        rest with
    | flows fb => exact ⟨fb, rfl, by rw [hres] at h; exact h⟩
    | reject s w => rw [hres] at h; exact h.elim
  obtain ⟨fb, hchk, hterm⟩ := hres
  have hw : worldLe
      { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV v)] :: eval'.map (fun x => [normalizeAtom η (typeOfV x)]) }
      { η := η, Γ := envTyOf η env, σ := T :: eval'.map (fun x => [normalizeAtom η (typeOfV x)]) } :=
    ⟨rfl, envLe_refl _,
      stackLe_cons_intro hslot (stackLe_refl _),
      envCov_refl _ _,
      stackCov_cons_intro hcov (stackCov_refl _ _)⟩
  obtain ⟨fb', h', ht'⟩ :=
    checkSeq_specialize_partial sigs r _ _ rest hsc hw hchk hterm
  rw [h']
  exact ht'

theorem frameTyped_kMkList {sigs : SigTable} {r : Ty} {n : Nat}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    {ts σ' : List Ty} (hsc : sigParamsClosed sigs) (hlen : ts.length = n)
    (hσ : eval.map (fun x => [normalizeAtom η (typeOfV x)]) = ts ++ σ')
    (hall : ts.all (fun t => tmoves t anyT) = Bool.true)
    (h : frameTyped sigs η r ⟨.kMkList n :: rest, env, eval, ret⟩) :
    frameTyped sigs η r
      ⟨rest, env, .listV (eval.take ts.length).reverse :: eval.drop ts.length, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hdrop : σ' = (eval.map (fun x => [normalizeAtom η (typeOfV x)])).drop ts.length := by
    rw [hσ, List.drop_append]
    simp
  have hσ' : ({ η := η, Γ := envTyOf η env, σ := eval.map (fun x => [normalizeAtom η (typeOfV x)]) } : World).σ
      = ts ++ σ' := hσ
  have hstep : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
      (Instr.kMkList n :: rest)
      = checkSeq sigs r { η := η, Γ := envTyOf η env, σ := [.anyValue .list] :: σ' } rest := by
    have h0 := checkSeq_kMkList (sigs := sigs) (r := r) (rest := rest)
      (W := { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) })
      hσ' hall
    rw [hlen] at h0
    exact h0
  have hcoarse : (match checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := [.anyValue .list] :: σ' } rest with
    | .flows fb => partialTerminal fb = Bool.true
    | x => False) := by
    rw [hstep] at h
    exact h
  rw [hdrop, ← List.map_drop] at hcoarse
  exact frameTyped_pushRefine (v := .listV (eval.take ts.length).reverse)
    (ret := ret) hsc
    (T := [.anyValue .list])
    ⟨by simp [tyLe, tmoves, tmovesV, typeOfV, tagOf, normalizeAtom], by simp⟩
    (atomCov_single (atomCov_of_pure_cover η
      (by simp [tmovesV, typeOfV, tagOf, normalizeAtom]) pureAtomDeep_bool))
    hcoarse

theorem frameTyped_kMkList_reject {sigs : SigTable} {r : Ty} {n : Nat}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hshort : eval.length < n) :
    frameTyped sigs η r ⟨.kMkList n :: rest, env, eval, ret⟩ = False := by
  simp only [frameTyped, frameWorld, checkSeq, step1,
    popTyN_anyT_short n (eval.map (fun x => [normalizeAtom η (typeOfV x)])) (by
      simp only [List.length_map]
      exact hshort)]

theorem SR_kMkList (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (n : Nat) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kMkList n) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          by_cases hshort : eval.length < n
          · exfalso
            have h1 : frameTyped sigs η (sigRetTy sigs ret)
                ⟨.kMkList n :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
            rw [frameTyped_kMkList_reject hshort] at h1
            exact h1.elim
          · -- split the stack at n and refine
            have hlen : n ≤ eval.length := by omega
            have hsplit : eval.map (fun v => [normalizeAtom η (typeOfV v)])
                = (eval.map (fun x => [normalizeAtom η (typeOfV x)])).take n
                  ++ (eval.map (fun x => [normalizeAtom η (typeOfV x)])).drop n :=
              (List.take_append_drop n _).symm
            have htake : ((eval.map (fun x => [normalizeAtom η (typeOfV x)])).take n).length = n :=
              List.length_take_of_le (by simp only [List.length_map]; omega)
            have hall : ((eval.map (fun x => [normalizeAtom η (typeOfV x)])).take n).all
                (fun t => tmoves t anyT) = Bool.true := by
              cases hall : ((eval.map (fun x => [normalizeAtom η (typeOfV x)])).take n).all
                  (fun t => tmoves t anyT) with
              | true => rfl
              | false =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kMkList n :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
                  simp only [frameTyped, frameWorld] at h1
                  rw [hsplit] at h1
                  simp only [checkSeq, step1, popTyN_anyT_append htake, hall,
                    reduceIte] at h1
                  exact h1.elim
            simp only [fstep] at ⊢
            rw [if_neg (by omega)]
            simp only [stateTyped, framesTypedFrom] at ⊢
            have hf : frameTyped sigs η (sigRetTy sigs ret)
                ⟨.kMkList n :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
            have hft := frameTyped_kMkList (n := n)
              (ts := (eval.map (fun x => [normalizeAtom η (typeOfV x)])).take n)
              (σ' := (eval.map (fun x => [normalizeAtom η (typeOfV x)])).drop n)
              hsc htake hsplit hall hf
            rw [htake] at hft
            obtain ⟨hhk, hwf⟩ := heapOk_framesWf_mkList (n := n)
              hpre.2.1 hpre.2.2.1
            refine ⟨η, hpre.1, hhk, hwf, ⟨hft, hpre.2.2.2.1.2⟩, ?_⟩
            rw [machineRet_head_swap]
            exact hpre.2.2.2.2

theorem checkSeq_kNewSlot {sigs : SigTable} {r : Ty} {W : World}
    {sn : «String»} {ord : Nat} {t : Ty} {σ' : List Ty} {rest : List Instr}
    (hσ : W.σ = t :: σ') (hsn : slotOfName sn = some ord)
    (htm : tmoves t anyT = Bool.true) :
    checkSeq sigs r W (.kNewSlot sn :: rest)
      = checkSeq sigs r { W with σ := objT :: σ' } rest := by
  simp only [checkSeq, step1, hσ, hsn, popTy, htm, reduceIte,
    Option.bind, Option.some.injEq, forkTC, List.foldl, mergeTC_noFlows]

theorem frameTyped_kNewSlot {sigs : SigTable} {r : Ty} {sn : «String»}
    {ord nl : Nat} {rest : List Instr} {env : Env} {eval : List JSValue}
    {ret : «String»} {v : JSValue}
    (hsc : sigParamsClosed sigs) (hsn : slotOfName sn = some ord)
    (h : frameTyped sigs η r ⟨.kNewSlot sn :: rest, env, v :: eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .obj nl :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  cases htm2 : tmoves [normalizeAtom η (typeOfV v)] anyT with
  | false =>
      simp only [checkSeq, step1, hsn, popTy, htm2, reduceIte] at h
      exact h.elim
  | true =>
      have hstep : checkSeq sigs r
          ⟨η, envTyOf η env, [normalizeAtom η (typeOfV v)] :: eval.map (fun v2 => [normalizeAtom η (typeOfV v2)])⟩
          (Instr.kNewSlot sn :: rest)
          = checkSeq sigs r
            ⟨η, envTyOf η env, objT :: eval.map (fun v2 => [normalizeAtom η (typeOfV v2)])⟩
            rest :=
        checkSeq_kNewSlot (W := ⟨η, envTyOf η env,
            [normalizeAtom η (typeOfV v)] :: eval.map (fun v2 => [normalizeAtom η (typeOfV v2)])⟩) rfl hsn htm2
      rw [hstep] at h
      have hnlcov : tyCov η [normalizeAtom η (typeOfV (JSValue.obj nl))] objT := by
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        rw [show normalizeAtom η (typeOfV (JSValue.obj nl))
          = VTy.anyValue (Ctor.obj (η nl)) from rfl]
        cases hnl : η nl with
        | true =>
          exact ⟨VTy.anyValue (Ctor.obj Bool.true), by simp [objT],
            atomCov_refl η _⟩
        | false =>
          exact ⟨VTy.anyValue (Ctor.obj Bool.false), by simp [objT],
            atomCov_refl η _⟩
      exact frameTyped_pushRefine (v := .obj nl) (eval' := eval) (ret := ret) hsc
        (T := objT)
        ⟨by simp [tyLe, tmoves, tmovesV, typeOfV, tagOf, normalizeAtom, objT], by simp⟩
        hnlcov h

theorem frameTyped_kNewSlot_reject {sigs : SigTable} {r : Ty} {sn : «String»}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    (hnone : slotOfName sn = none) :
    frameTyped sigs η r ⟨.kNewSlot sn :: rest, env, eval, ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1, hnone]

/- ## Fresh-location η transfer -/

def atomNoObj : VTy → Prop
  | .isValue (.obj _) => False
  | .complN p => atomNoObj p
  | _ => True

def tyNoObj (t : Ty) : Prop := ∀ a ∈ t, atomNoObj a

def atomLocsOf : VTy → List Nat
  | .isValue (.obj l) => [l]
  | .complN p => atomLocsOf p
  | _ => []

theorem atomNoObj_of_locsNil {a : VTy} (h : atomLocsOf a = []) : atomNoObj a := by
  cases a with
  | isValue v =>
      cases v with
      | obj l => simp [atomLocsOf] at h
      | undefined | null | boolean _ | number _ | str _ | listV _
        | descV _ | compl _ _ => trivial
  | complN p => simp only [atomNoObj, atomLocsOf] at h ⊢
                exact atomNoObj_of_locsNil h
  | complT | anyValue _ | desc _ | notPresent => trivial

theorem atomLocsOf_typeOfV (v : JSValue) :
    ∀ l ∈ atomLocsOf (typeOfV v), l ∈ locsOf v := by
  cases v with
  | obj l => intro l' hl'; simp only [typeOfV, atomLocsOf, List.mem_singleton] at hl'
             obtain rfl := hl'; simp [locsOf]
  | undefined | null | boolean _ | number _ | str _ | listV _ | descV _ =>
      intro l' hl'; simp [typeOfV, atomLocsOf] at hl'
  | compl b w =>
      cases b
      · intro l' hl'
        simp only [typeOfV, atomLocsOf] at hl'
        rw [locsOf_compl Bool.false w]
        exact atomLocsOf_typeOfV w l' hl'
      · intro l' hl'; simp [typeOfV, atomLocsOf] at hl'

theorem meetAtom_eq {a b : VTy} {m : VTy} (hm : meetAtom a b = some m) :
    m = a ∨ m = b := by
  cases a with
  | isValue v =>
      cases b with
      | isValue w =>
          simp only [meetAtom] at hm
          split at hm
          · cases hm; exact Or.inl rfl
          · cases hm
      | complN q =>
          cases hm
      | complT =>
          cases hm
      | anyValue c' =>
          simp only [meetAtom] at hm
          split at hm
          · cases hm; exact Or.inl rfl
          · cases hm
      | desc fs' =>
          cases hm
      | notPresent =>
          cases hm
  | complN p =>
      cases b with
      | isValue w =>
          cases hm
      | complN q =>
          cases hm
      | complT =>
          cases hm
      | anyValue c' =>
          cases hm
      | desc fs' =>
          cases hm
      | notPresent =>
          cases hm
  | complT =>
      cases b with
      | isValue w =>
          cases hm
      | complN q =>
          cases hm
      | complT =>
          cases hm
      | anyValue c' =>
          cases hm
      | desc fs' =>
          cases hm
      | notPresent =>
          cases hm
  | anyValue c =>
      cases b with
      | isValue w =>
          simp only [meetAtom] at hm
          split at hm
          · cases hm; exact Or.inr rfl
          · cases hm
      | complN q =>
          cases hm
      | complT =>
          cases hm
      | anyValue c' =>
          simp only [meetAtom] at hm
          split at hm
          · cases hm; exact Or.inl rfl
          · cases hm
      | desc fs' =>
          cases c with
          | desc => simp only [meetAtom] at hm; cases hm; exact Or.inr rfl
          | undef | null | bool | num | str | obj _ | list => cases hm
      | notPresent =>
          cases hm
  | desc fs =>
      cases b with
      | isValue w =>
          cases hm
      | complN q =>
          cases hm
      | complT =>
          cases hm
      | anyValue c' =>
          cases c' with
          | desc => simp only [meetAtom] at hm; cases hm; exact Or.inl rfl
          | undef | null | bool | num | str | obj callable | list => cases hm
      | desc fs' =>
          simp only [meetAtom] at hm
          split at hm
          · cases hm; exact Or.inl rfl
          · cases hm
      | notPresent =>
          cases hm
  | notPresent =>
      cases b with
      | isValue w =>
          cases hm
      | complN q =>
          cases hm
      | complT =>
          cases hm
      | anyValue c' =>
          cases hm
      | desc fs' =>
          cases hm
      | notPresent =>
          simp only [meetAtom] at hm
          cases hm; exact Or.inl rfl

theorem meetAtom_noObj {a b : VTy} (ha : atomNoObj a) (hb : atomNoObj b)
    {m : VTy} (hm : meetAtom a b = some m) : atomNoObj m := by
  rcases meetAtom_eq hm with rfl | rfl
  · exact ha
  · exact hb

theorem mem_meetTy {S T : Ty} {a : VTy} (h : a ∈ meetTy S T) :
    ∃ b ∈ S, ∃ c ∈ T, meetAtom b c = some a := by
  simp only [meetTy, List.mem_flatMap] at h
  obtain ⟨b, hb, hbu⟩ := h
  refine ⟨b, hb, ?_⟩
  obtain ⟨c, hc, hcu⟩ := hbu
  refine ⟨c, hc, ?_⟩
  revert hcu
  cases hme : meetAtom b c with
  | none => intro hcu; simp at hcu
  | some m =>
      intro hcu
      simp only at hcu
      rcases List.mem_cons.mp hcu with rfl | h'
      · rfl
      · cases h'

theorem meetTy_noObj {S T : Ty} (hS : tyNoObj S) (hT : tyNoObj T) :
    ∀ a ∈ meetTy S T, atomNoObj a := by
  intro a ha
  obtain ⟨b, hb, c, hc, hme⟩ := mem_meetTy ha
  exact meetAtom_noObj (hS b hb) (hT c hc) hme

theorem removeAtom_noObj {a : VTy} {T : Ty} (ha : atomNoObj a) :
    ∀ b ∈ removeAtom a T, atomNoObj b := by
  intro b hb
  simp only [removeAtom] at hb
  split at hb
  · cases hb
  · split at hb
    · split at hb
      · cases hb
      · split at hb
        · rcases List.mem_cons.mp hb with rfl | hb <;> trivial
        · split at hb
          · rcases List.mem_cons.mp hb with rfl | hb <;> trivial
          · rcases List.mem_cons.mp hb with rfl | hb
            · trivial
            · cases hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · cases hb

theorem removeTy_noObj {S T : Ty} (hS : tyNoObj S) :
    ∀ a ∈ removeTy S T, atomNoObj a := by
  intro a ha
  simp only [removeTy, List.mem_flatMap] at ha
  obtain ⟨b, hb, hba⟩ := ha
  exact removeAtom_noObj (hS b hb) a hba

theorem complNormals_noObj {t : Ty} (h : tyNoObj t) : tyNoObj (complNormals t) := by
  intro a ha
  simp only [complNormals, List.mem_filterMap] at ha
  obtain ⟨b, hb, hba⟩ := ha
  revert hba
  cases b with
  | complN p =>
      intro hba
      simp only at hba
      cases hba
      exact h _ hb
  | isValue _ | complT | anyValue _ | desc _ | notPresent =>
      intro hba
      simp only at hba
      cases hba

theorem mem_option_map {α β : Type} (f : α → β) (o : Option α) (y : β)
    (h : y ∈ o.map f) : ∃ x, o = some x ∧ y = f x := by
  cases o with
  | none => cases h
  | some x => cases h; exact ⟨x, rfl, rfl⟩

theorem mem_option_match {α β : Type} (o : Option α) (f : α → Option β) (y : β)
    (h : y ∈ match o with | some x => f x | none => none) :
    ∃ x, o = some x ∧ y ∈ f x := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem opt_pres {α β : Type} (o : Option α) (f : α → β) (P : β → Prop)
    (h : ∀ x, o = some x → P (f x)) {y : β}
    (hy : y ∈ o.map f) : P y := by
  cases o with
  | none => cases hy
  | some x => cases hy; exact h x rfl

theorem opt_pres_match {α β : Type} (o : Option α) (f : α → Option β)
    (P : β → Prop)
    (h : ∀ x, o = some x → ∀ y, y ∈ f x → P y) {y : β}
    (hy : y ∈ match o with | some x => f x | none => none) : P y := by
  cases o with
  | none => cases hy
  | some x => exact h x rfl y hy

theorem payloadOf_cons_two (p q : VTy) (l : Ty) :
    payloadOf (p.complN :: q.complN :: l)
      = (payloadOf (q.complN :: l)).map (fun ps => p :: ps) := by
  cases h : payloadOf (q.complN :: l) with
  | none => simp only [h, payloadOf, Option.map]
  | some ps => simp only [h, payloadOf, Option.map]

theorem payloadOf_single (p : VTy) : payloadOf [p.complN] = some [p] := rfl

theorem unwrapSlot_noObj {t : Ty} (h : tyNoObj t) :
    ∀ x ∈ unwrapSlot t, tyNoObj x := by
  have hrec : ∀ (l : Ty), (∀ b ∈ l, atomNoObj b) →
      ∀ x ∈ unwrapSlot l, tyNoObj x := by
    intro l
    induction l with
    | nil => intro _ x hx; cases hx; trivial
    | cons c l' ih =>
        intro hall x hx
        cases c with
        | complN p =>
            simp only [unwrapSlot] at hx
            refine opt_pres _ _ _ ?_ hx
            intro ps hxr a hax
            rcases List.mem_cons.mp hax with heq | hax
            · rw [heq]
              exact hall (.complN p) (List.mem_cons.mpr (Or.inl rfl))
            · exact ih (fun b hb => hall b (by simp [hb])) ps
                (by rw [hxr]; simp) a hax
        | isValue _ | complT | anyValue _ | desc _ | notPresent =>
            simp only [unwrapSlot] at hx
            cases hx
  exact hrec t (fun b hb => h b hb)

theorem bareOf_noObj {t : Ty} (h : tyNoObj t) :
    ∀ x ∈ bareOf t, tyNoObj x := by
  have hrec : ∀ (l : Ty), (∀ b ∈ l, atomNoObj b) →
      ∀ x ∈ bareOf l, tyNoObj x := by
    intro l
    induction l with
    | nil => intro _ x hx; cases hx; trivial
    | cons c l' ih =>
        intro hall x hx
        simp only [bareOf] at hx
        cases hcb : isBareVTy c with
        | false => rw [hcb] at hx; cases hx
        | true =>
            rw [hcb] at hx
            refine opt_pres _ _ _ ?_ hx
            intro ps hxr a hax
            rcases List.mem_cons.mp hax with heq | hax
            · rw [heq]
              exact hall _ (by simp)
            · exact ih (fun b hb => hall b (by simp [hb])) ps
                (by rw [hxr]; simp) a hax
  exact hrec t (fun b hb => h b hb)

theorem bareSlot_noObj {t : Ty} (h : tyNoObj t) :
    ∀ x ∈ bareSlot t, tyNoObj x := by
  have hrec : ∀ (l : Ty), (∀ b ∈ l, atomNoObj b) →
      ∀ x ∈ bareSlot l, tyNoObj x := by
    intro l
    induction l with
    | nil => intro _ x hx; cases hx; trivial
    | cons c l' ih =>
        intro hall x hx
        simp only [bareSlot] at hx
        cases hcb : isBareVTy c with
        | false => rw [hcb] at hx; cases hx
        | true =>
            rw [hcb] at hx
            refine opt_pres _ _ _ ?_ hx
            intro ps hxr a hax
            rcases List.mem_cons.mp hax with heq | hax
            · rw [heq]
              exact hall _ (by simp)
            · exact ih (fun b hb => hall b (by simp [hb])) ps
                (by rw [hxr]; simp) a hax
  exact hrec t (fun b hb => h b hb)

theorem payloadOf_noObj {t : Ty} (h : tyNoObj t) :
    ∀ x ∈ payloadOf t, tyNoObj x := by
  have hrec : ∀ (l : Ty), (∀ b ∈ l, atomNoObj b) →
      ∀ x ∈ payloadOf l, tyNoObj x := by
    intro l
    induction l with
    | nil => intro _ x hx; cases hx
    | cons c l' ih =>
        intro hall x hx
        cases c with
        | complN p =>
            cases l' with
            | nil =>
                cases hx
                intro a hax
                rcases List.mem_cons.mp hax with heq | hax
                · rw [heq]
                  exact hall (.complN p) (List.mem_cons.mpr (Or.inl rfl))
                · cases hax
            | cons d l'' =>
                cases d with
                | complN q =>
                    rw [payloadOf_cons_two] at hx
                    refine opt_pres _ _ _ ?_ hx
                    intro ps hxr a hax
                    rcases List.mem_cons.mp hax with heq | hax
                    · rw [heq]
                      exact hall (.complN p) (List.mem_cons.mpr (Or.inl rfl))
                    · exact ih (fun b hb => hall b (by simp [hb])) ps
                        (by rw [hxr]; simp) a hax
                | isValue _ | complT | anyValue _ | desc _ | notPresent =>
                    simp only [payloadOf] at hx
                    cases hx
        | isValue _ | complT | anyValue _ | desc _ | notPresent =>
            simp only [payloadOf] at hx
            cases hx
  exact hrec t (fun b hb => h b hb)

theorem payloadsOf_noObj {t : Ty} (h : tyNoObj t) :
    ∀ a ∈ payloadsOf t, atomNoObj a := by
  intro a ha
  simp only [payloadsOf, List.mem_flatMap] at ha
  obtain ⟨b, hb, hba⟩ := ha
  have h1 : atomNoObj b := h b hb
  cases b with
  | complN p =>
      have h2 : atomNoObj p := h1
      simp only at hba
      rcases List.mem_cons.mp hba with rfl | h'
      · exact h2
      · cases h'
  | isValue _ | complT | anyValue _ | desc _ | notPresent => simp at hba

theorem anyOf_noObj (cs : List Ctor) : ∀ a ∈ anyOf cs, atomNoObj a := by
  intro a ha
  simp only [anyOf, List.mem_map] at ha
  obtain ⟨c, _, rfl⟩ := ha
  trivial

theorem langT_noObj : ∀ a ∈ langT, atomNoObj a := anyOf_noObj langTags
theorem objT_noObj : ∀ a ∈ objT, atomNoObj a := by
  intro a ha
  simp only [objT, List.mem_cons] at ha
  rcases ha with rfl | rfl | h'
  · trivial
  · trivial
  · cases h'
theorem anyT_noObj : ∀ a ∈ anyT, atomNoObj a := anyOf_noObj anyTags

theorem complTy_noObj {cs : List Pending}
    (h : ∀ a ∈ complPayload cs, atomNoObj a) :
    ∀ a ∈ complTy cs, atomNoObj a := by
  intro a ha
  simp only [complTy, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨u, hu, hau⟩ := List.mem_flatten.mp ha
    obtain ⟨c, hc, hcu⟩ := List.mem_filterMap.mp hu
    cases c with
    | normal t =>
        obtain rfl := Option.some.inj hcu
        obtain ⟨p, hp, hap⟩ := List.mem_map.mp hau
        obtain rfl := hap
        refine h p (List.mem_flatten.mpr ⟨t, ?_, ?_⟩)
        · exact List.mem_filterMap.mpr ⟨_, hc, rfl⟩
        · exact hp
    | throw => simp at hcu
  · by_cases hct : complCanThrow cs = Bool.true
    · simp only [complTy, if_pos hct, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      cases ha
      trivial
    · simp only [complTy, hct, ite_false, List.append_nil] at ha
      cases ha

theorem noObj_mem3 {a : VTy}
    (h : a ∈ [.anyValue Ctor.null, .anyValue (Ctor.obj Bool.true),
      .anyValue (Ctor.obj Bool.false)]) : atomNoObj a := by
  rcases List.mem_cons.mp h with rfl | h
  · trivial
  · rcases List.mem_cons.mp h with rfl | h
    · trivial
    · rcases List.mem_cons.mp h with rfl | h
      · trivial
      · cases h

theorem noObj_mem_single {a : VTy} {x : VTy} (h : a ∈ [x])
    (hx : atomNoObj x) : atomNoObj a := by
  rcases List.mem_cons.mp h with rfl | h'
  · exact hx
  · cases h'

theorem mopResult_noObj_t (nm : «String») :
    ∀ c ∈ mopResult nm, ∀ a ∈ complPayload [c], atomNoObj a := by
  intro c hc a ha
  cases c with
  | normal t =>
      · by_cases h1 : nm = "Get"
        · subst h1
          simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
            Pending.normal.injEq] at hc
          rcases hc with rfl | hc <;>
            first
              | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                 exact langT_noObj a ha)
              | cases hc
        · by_cases h2 : nm = "Call"
          · subst h2
            simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
              Pending.normal.injEq] at hc
            rcases hc with rfl | hc <;>
              first
                | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                   exact langT_noObj a ha)
                | cases hc
          · by_cases h3 : nm = "Iterator"
            · subst h3
              simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                Pending.normal.injEq] at hc
              rcases hc with rfl | hc <;>
                first
                  | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                     exact objT_noObj a ha)
                  | cases hc
            · by_cases h4 : nm = "NextMethod"
              · subst h4
                simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                  Pending.normal.injEq] at hc
                rcases hc with rfl | hc <;>
                  first
                    | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                       exact langT_noObj a ha)
                    | cases hc
              · by_cases h5 : nm = "Done"
                · subst h5
                  simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                    Pending.normal.injEq] at hc
                  rcases hc with rfl | hc <;>
                    first
                      | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                         exact langT_noObj a ha)
                      | cases hc
                · by_cases h6 : nm = "Value"
                  · subst h6
                    simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                      Pending.normal.injEq] at hc
                    rcases hc with rfl | hc <;>
                      first
                        | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                           exact langT_noObj a ha)
                        | cases hc
                  · by_cases h7 : nm = "Getter"
                    · subst h7
                      simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                        Pending.normal.injEq] at hc
                      rcases hc with rfl | hc <;>
                        first
                          | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                             exact langT_noObj a ha)
                          | cases hc
                    · by_cases h8 : nm = "Setter"
                      · subst h8
                        simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                          Pending.normal.injEq] at hc
                        rcases hc with rfl | hc <;>
                          first
                            | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                               exact langT_noObj a ha)
                            | cases hc
                      · by_cases h9 : nm = "GetPrototypeOf"
                        · subst h9
                          simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                            Pending.normal.injEq] at hc
                          rcases hc with rfl | hc <;>
                            first
                              | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil, List.cons_append, objT] at ha
                                 exact noObj_mem3 ha)
                              | cases hc
                        · by_cases h10 : nm = "Writable"
                          · subst h10
                            simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                              Pending.normal.injEq] at hc
                            rcases hc with rfl | hc <;>
                              first
                                | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                   exact noObj_mem_single ha trivial)
                                | cases hc
                          · by_cases h11 : nm = "Enumerable"
                            · subst h11
                              simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                                Pending.normal.injEq] at hc
                              rcases hc with rfl | hc <;>
                                first
                                  | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                     exact noObj_mem_single ha trivial)
                                  | cases hc
                            · by_cases h12 : nm = "Configurable"
                              · subst h12
                                simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                                  Pending.normal.injEq] at hc
                                rcases hc with rfl | hc <;>
                                  first
                                    | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                       exact noObj_mem_single ha trivial)
                                    | cases hc
                              · by_cases h13 : nm = "GetOwnProperty"
                                · subst h13
                                  simp only [mopResult, List.mem_cons, List.not_mem_nil, or_false,
                                    Pending.normal.injEq] at hc
                                  rcases hc with rfl | hc <;>
                                    first
                                      | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                         exact noObj_mem_single ha trivial)
                                      | (rcases hc with rfl | hc <;>
                                          first
                                            | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                               exact noObj_mem_single ha trivial)
                                            | (rcases hc with rfl | hc <;>
                                                first
                                                  | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                                     exact noObj_mem_single ha trivial)
                                                  | cases hc))
                                      | cases hc
                                · simp only [mopResult, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                                    h13, List.mem_cons, List.not_mem_nil, or_false, Pending.normal.injEq] at hc
                                  rcases hc with rfl | hc <;>
                                    first
                                      | (simp only [complPayload, List.filterMap_nil, List.filterMap_cons, List.flatten_nil, List.flatten_cons, List.nil_append, List.append_nil] at ha
                                         exact anyT_noObj a ha)
                                      | cases hc
  | throw =>
      simp [complPayload] at ha

theorem mopPayload_noObj (nm : «String») : ∀ a ∈ mopPayload nm, atomNoObj a := by
  intro a ha
  simp only [mopPayload, complPayload, List.mem_flatten, List.mem_filterMap] at ha
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨c, hc, hcu⟩ := hu
  cases c with
  | normal t =>
      obtain rfl := Option.some.inj hcu
      have hpleq : complPayload [Pending.normal t] = t := by
        simp [complPayload]
      exact mopResult_noObj_t nm (.normal t) hc a (by rw [hpleq]; exact hau)
  | throw => simp at hcu

def extendCallableTy (η : HeapCallableTy) (nl : Nat) :
    HeapCallableTy := fun l => if l = nl then Bool.false else η l

theorem extendCallableTy_ne {η : HeapCallableTy} {nl l : Nat}
    (hne : l ≠ nl) : extendCallableTy η nl l = η l := by
  simp only [extendCallableTy, if_neg hne]

theorem normalizeAtom_extend_ne {η : HeapCallableTy} {nl : Nat}
    {v : JSValue} (hv : ∀ l ∈ locsOf v, l ≠ nl) :
    normalizeAtom η (typeOfV v)
      = normalizeAtom (extendCallableTy η nl) (typeOfV v) := by
  cases v with
  | obj loc =>
      simp only [normalizeAtom, typeOfV, extendCallableTy_ne (hv loc (by simp [locsOf]))]
  | compl abrupt w =>
      cases abrupt with
      | false =>
          simpa [normalizeAtom, typeOfV, locsOf_compl] using
            normalizeAtom_extend_ne (η := η) (nl := nl)
              (fun l hl => hv l (by simp [locsOf_compl]; exact hl))
      | true => rfl
  | undefined | null | boolean _ | number _ | str _
    | listV _ | descV _ => rfl

theorem heapOk_frameLocs_lt {heap : Heap} {nl : Nat} :
    ∀ (fs : List Fr), heapOk heap nl fs →
      ∀ f ∈ fs, ∀ l ∈ frameLocs f, l < nl := by
  intro fs
  induction fs with
  | nil => intro _ f hf; cases hf
  | cons f fs ih =>
      intro h g hg l hl
      by_cases hfg : g = f
      · subst hfg
        exact (h.1 l hl).1
      · exact ih h.2 g
          ((List.mem_cons.mp hg).resolve_left hfg) l hl

theorem extendCallableTy_self {η : HeapCallableTy} {nl : Nat}
    (hnl : η nl = Bool.false) : extendCallableTy η nl = η := by
  funext l
  by_cases hln : l = nl
  · subst hln
    simp [extendCallableTy, hnl]
  · simp only [extendCallableTy, if_neg hln]

theorem heapOk_fresh {heap : Heap} {nl : Nat} :
    ∀ (fs : List Fr), heapOk heap nl fs → ∀ l, nl ≤ l → heap l = none := by
  intro fs
  induction fs with
  | nil => intro h l hl; exact h.2 l hl
  | cons f fs ih => intro h l hl; exact ih h.2 l hl

theorem SR_kNewSlot (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (sn : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kNewSlot sn) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre
          cases hsn : slotOfName sn with
          | none =>
              exfalso
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kNewSlot sn :: stmts, env, eval, ret⟩ :=
                hpre.2.2.2.1.1
              rw [frameTyped_kNewSlot_reject hsn] at h1
              exact h1.elim
          | some ord =>
              cases eval with
              | nil =>
                  exfalso
                  have h1 : frameTyped sigs η (sigRetTy sigs ret)
                      ⟨.kNewSlot sn :: stmts, env, [], ret⟩ :=
                    hpre.2.2.2.1.1
                  simp only [frameTyped, frameWorld, List.map_nil, checkSeq,
                    step1, hsn, popTy] at h1
              | cons v eval' =>
                  simp only [withHead] at ⊢
                  simp only [fstep, hsn, objWith, stateTyped,
                    framesTypedFrom] at ⊢
                  have hobjrefs :
                      objRefs { objWith Kind.ordinary none with
                          slots := [(ord, v)] } = [] := rfl
                  have hprotonone :
                      { objWith Kind.ordinary none with
                          slots := [(ord, v)] }.proto = none := rfl
                  have hdescnone : ∀ d ∈
                      ({ objWith Kind.ordinary none with
                          slots := [(ord, v)] }.props.map Prod.snd),
                      descriptorComplete d := by
                    intro d hd
                    simp only [objWith] at hd
                    cases hd
                  have hfresh := heapOk_fresh _ hpre.2.1 nl (Nat.le_refl nl)
                  have hηnl : η nl = Bool.false := by
                    rw [hpre.1 nl]
                    simp [runtimeCallable, hfresh]
                  have hηext : extendCallableTy η nl = η :=
                    extendCallableTy_self hηnl
                  have hcall :=
                    heapCallabilityOk_heapSet (heap := heap) (nl := nl)
                      (o := { objWith Kind.ordinary none with
                          slots := [(ord, v)] })
                      rfl η hpre.1
                  have hcall' : heapCallabilityOk
                      (heapSet heap nl
                        { objWith Kind.ordinary none with slots := [(ord, v)] })
                      η := by
                    rw [← hηext]
                    exact hcall
                  have hheap :=
                    heapOk_heapSet_succ (heap := heap) (nl := nl)
                      (o := { objWith Kind.ordinary none with
                          slots := [(ord, v)] })
                      hobjrefs hprotonone hdescnone _ hpre.2.1
                  have houtheap :
                      heapOk (heapSet heap nl
                          { objWith Kind.ordinary none with slots := [(ord, v)] })
                        (nl + 1)
                        (⟨stmts, env, .obj nl :: eval', ret⟩ :: fs') :=
                    heapOk_cons_intro
                      (f := ⟨stmts, env, .obj nl :: eval', ret⟩) (by
                        intro l hl
                        rcases mem_frameLocs_cons_eval
                          (v := .obj nl) (eval := eval') (env := env) hl with
                          hloc | hrest
                        · have heq : l = nl := by
                            simpa [locsOf] using hloc
                          rw [heq]
                          exact ⟨Nat.lt_succ_self nl, by
                            rw [heapSet_get_self heap nl
                              { objWith Kind.ordinary none with
                                slots := [(ord, v)] }]
                            rfl⟩
                        · obtain ⟨hlt, hsome⟩ := hpre.2.1.1 l (by
                            show l ∈ (locsOf v
                              ++ List.flatMap locsOf eval')
                              ++ List.flatMap locsOf (List.map Prod.snd env)
                            rcases List.mem_append.mp hrest with he | henv
                            · exact List.mem_append.mpr
                                (Or.inl (List.mem_append.mpr (Or.inr he)))
                            · exact List.mem_append.mpr (Or.inr henv))
                          exact ⟨Nat.lt_succ_of_lt hlt, by
                            rw [heapSet_get_ne (Nat.ne_of_lt hlt)]
                            exact hsome⟩)
                      hheap.2
                  have hwfbase :=
                    framesWf_heapSet_succ (heap := heap) (nl := nl)
                      (o := { objWith Kind.ordinary none with
                          slots := [(ord, v)] })
                      _ hpre.2.2.1
                  have houtwf :
                      framesWf (heapSet heap nl
                          { objWith Kind.ordinary none with slots := [(ord, v)] })
                        (nl + 1)
                        (⟨stmts, env, .obj nl :: eval', ret⟩ :: fs') :=
                    ⟨instrsWf_heapSet_succ _
                        (instrsWf_tail hpre.2.2.1.1), hwfbase.2⟩
                  refine ⟨η, hcall', houtheap, houtwf,
                    ⟨frameTyped_kNewSlot (ord := ord) hsc hsn
                       hpre.2.2.2.1.1,
                      hpre.2.2.2.1.2⟩, ?_⟩
                  rw [machineRet_head_swap]
                  exact hpre.2.2.2.2

theorem checkSeq_kPrim1_bool {sigs : SigTable} {r : Ty} {p : Prim}
    {Γ : TyEnv} {σ' : List Ty} {rest : List Instr} {v : JSValue}
    (hp : primTys p = some (anyT, [.anyValue .bool]))
    (htop : tmoves [normalizeAtom η (typeOfV v)] anyT = Bool.true) :
    checkSeq sigs r { η := η, Γ := Γ, σ := [normalizeAtom η (typeOfV v)] :: σ' } (.kPrim1 p :: rest)
      = checkSeq sigs r { η := η, Γ := Γ, σ := [.anyValue .bool] :: σ' } rest := by
  have htop' : tmoves [normalizeAtom η (typeOfV v)]
      (.anyValue .undef :: .anyValue .null :: .anyValue .bool :: .anyValue .num
        :: .anyValue .str :: (List.map VTy.anyValue objTags
          ++ [.anyValue .list, .anyValue .desc])) = Bool.true := by
    simpa [anyT, anyTags, langTags, anyOf] using htop
  cases p <;> simp [checkSeq, step1, primTys, popTy, htop', forkTC, List.foldl,
    mergeTC_noFlows, anyT, anyTags, langTags, anyOf] at hp ⊢

theorem tyLe_typeOfV_anyT_of_not_compl {v : JSValue}
    (hv : ¬ ∃ b w, v = JSValue.compl b w) :
    tyLe [normalizeAtom η (typeOfV v)] anyT := by
  apply tyLe_of_atom_cov
  intro a' ha'
  simp only [List.mem_singleton] at ha'
  subst a'
  cases v with
  | compl b w => exact False.elim (hv ⟨b, w, rfl⟩)
  | undefined =>
      exact ⟨.anyValue .undef, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
  | null =>
      exact ⟨.anyValue .null, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
  | boolean b =>
      exact ⟨.anyValue .bool, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
  | number n =>
      exact ⟨.anyValue .num, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
  | str s =>
      exact ⟨.anyValue .str, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
  | obj a =>
      refine ⟨.anyValue (.obj (η a)), ?_, by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
      cases hη : η a <;> simp [anyT, anyTags, langTags, anyOf, objTags, hη]
  | listV xs =>
      exact ⟨.anyValue .list, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, tagOf, normalizeAtom]⟩
  | descV d =>
      exact ⟨.anyValue .desc, by simp [anyT, anyTags, langTags, anyOf], by simp [typeOfV, tmovesV, normalizeAtom]⟩

theorem typeOfV_le_anyT_of_not_compl {v : JSValue}
    (hv : ¬ ∃ b w, v = JSValue.compl b w) :
    tmoves [normalizeAtom η (typeOfV v)] anyT = Bool.true :=
  tyLe_typeOfV_anyT_of_not_compl hv

theorem slotLe_bool_result (η : HeapCallableTy) (b : Bool) :
    slotLe [normalizeAtom η (typeOfV (JSValue.boolean b))] [.anyValue .bool] := by
  constructor
  · apply tyLe_of_atom_cov
    intro a' ha'
    simp only [List.mem_singleton] at ha'
    subst a'
    refine ⟨.anyValue .bool, by simp, ?_⟩
    cases b <;> simp [typeOfV, tmovesV, tagOf, normalizeAtom]
  · simp

theorem frameTyped_prim_bool_bare {sigs : SigTable} {r : Ty} {p : Prim}
    {v : JSValue} {b : Bool} {rest : List Instr}
    {env : Env} {eval' : List JSValue} {ret : «String»}
    (hp : primTys p = some (anyT, [.anyValue .bool]))
    (hsc : sigParamsClosed sigs)
    (hv : ¬ ∃ c w, v = JSValue.compl c w)
    (h : frameTyped sigs η r ⟨.kPrim1 p :: rest, env, v :: eval', ret⟩) :
    frameTyped sigs η r ⟨rest, env, JSValue.boolean b :: eval', ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [checkSeq_kPrim1_bool hp (typeOfV_le_anyT_of_not_compl hv)] at h
  exact frameTyped_pushRefine (ret := ret) hsc (T := [.anyValue .bool])
    (slotLe_bool_result η b)
    (atomCov_single atomCov_boolSing_class) h

theorem frameTyped_prim_bool_reject_compl {sigs : SigTable} {r : Ty} {p : Prim}
    {rest : List Instr} {env : Env} {eval' : List JSValue} {ret : «String»}
    (hp : primTys p = some (anyT, [.anyValue .bool])) (b : Bool) (v : JSValue) :
    frameTyped sigs η r ⟨.kPrim1 p :: rest, env, .compl b v :: eval', ret⟩ = False := by
  cases b <;> cases p <;>
    simp [frameTyped, frameWorld, checkSeq, step1, primTys, popTy, anyT, anyTags,
      langTags, anyOf, tmoves, tmovesV, typeOfV, normalizeAtom] at hp ⊢

theorem applyPrim_bool_of_primTys_bool (p : Prim)
    (hp : primTys p = some (anyT, [.anyValue .bool])) :
    ∀ (heap : Heap) (v : JSValue), ∃ b, applyPrim heap p v = JSValue.boolean b := by
  cases p <;> simp [primTys, applyPrim, anyT, anyTags, langTags, anyOf] at hp ⊢

theorem SR_kPrim1_bool (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy) (p : Prim)
    (s : FM) (r : Ty)
    (hp : primTys p = some (anyT, [.anyValue .bool])) :
    SR_arm sigs reg η (.kPrim1 p) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone v fs heap nl n => exact ⟨η, hpre⟩
  | fell fs heap nl n => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases eval with
          | nil =>
              exfalso
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kPrim1 p :: stmts, env, [], ret⟩ := hpre.2.2.2.1.1
              cases p <;> simp [primTys] at hp <;>
                simp [frameTyped, frameWorld, checkSeq, step1, primTys, popTy,
                  anyT, anyTags, langTags, anyOf] at h1
          | cons v eval' =>
              by_cases hv : ∃ c w, v = JSValue.compl c w
              · rcases hv with ⟨c, w, rfl⟩
                exfalso
                have h1 : frameTyped sigs η (sigRetTy sigs ret)
                    ⟨.kPrim1 p :: stmts, env, .compl c w :: eval', ret⟩ := hpre.2.2.2.1.1
                rw [frameTyped_prim_bool_reject_compl (p := p) hp] at h1
                exact h1.elim
              · obtain ⟨b, hb⟩ := applyPrim_bool_of_primTys_bool p hp heap v
                simp only [fstep] at ⊢
                rw [hb]
                obtain ⟨hhk, hwf⟩ := heapOk_framesWf_pushempty
                  (i := .kPrim1 p) (w := v) (v' := .boolean b)
                  (by simp [locsOf]) hpre.2.1 hpre.2.2.1
                refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_prim_bool_bare (p := p) hp (b := b) hsc hv hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
                · rw [machineRet_head_swap]
                  exact hpre.2.2.2.2

theorem frameTyped_kEval_fused {sigs : SigTable} {r : Ty} {e : Expr}
    {x : «String»} {p : Prim} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»}
    (hchk : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
      (.kEval e :: rest)
      = checkSeq sigs r
        { η := η, Γ := envTyOf η env, σ := eval.map (fun v => [normalizeAtom η (typeOfV v)]) }
        (.kTestVar x p :: rest))
    (h : frameTyped sigs η r ⟨.kEval e :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨.kTestVar x p :: rest, env, eval, ret⟩ := by
  simp only [frameTyped, frameWorld] at h ⊢
  rw [hchk] at h
  exact h

theorem SR_kEval_isObject_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isObject (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pIsObj) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pIsObj)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isNotObject_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isNotObject (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pIsNotObj) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pIsNotObj)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isNotUndefined_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isNotUndefined (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pIsNotU) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pIsNotU)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isU_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isU (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pIsU) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pIsU)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_hasCall_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.hasCall (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pHasCall) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pHasCall)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_hasCtor_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.hasCtor (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pHasCtor) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pHasCtor)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isBoolVal_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (b : Bool) (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isBoolVal b (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x (if b then .pIsTrue else .pIsFalse))
            hpre.2.1 hpre.2.2.1 ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x)
            (p := if b then .pIsTrue else .pIsFalse)
            (by cases b <;> simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isStrVal_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (sv : «String») (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isStrVal sv (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x (.pIsStr sv)) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pIsStr sv)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_hasField_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (nm : «String») (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.hasField nm (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x (.pHasField nm)) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pHasField nm)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isNullOrUnd_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isNullOrUnd (.nv x))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          simp only [fstep] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x .pNullOrUnd) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pNullOrUnd)
            (by simp [checkSeq]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isBoolVal_call_nv_fused (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (b : Bool) (f : «String») (x : «String») (s : FM) (r : Ty)
    (hf : fusedPred f = Bool.true) :
    SR_arm sigs reg η (.kEval (.isBoolVal b (.call f [.nv x]))) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f' fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f'
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          have hcond : ((f == "IsDataDescriptor" || f == "IsAccessorDescriptor")
              || f == "IsCallable") = Bool.true := hf
          simp only [fstep, hcond] at ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x (.pPred f b)) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (x := x) (p := .pPred f b)
            (by simp [checkSeq, hf]) hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem split1_pIsObj_singleton {Γ : TyEnv} {x : «String»} {v : JSValue}
    {σ : List Ty}
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    split1 x objT { η := η, Γ := Γ, σ := σ }
      = [{ η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (isObjV v))] :: σ }] := by
  cases v with
  | compl b w =>
      cases b <;> cases w <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
        removeTy, removeAtom, tmovesV, isObjV, tagOf, isBoolClass, isBoolSing, normalizeAtom, objT]
  | obj loc =>
      cases hnl : η loc <;>
        simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
          objT, tmovesV, isObjV, tagOf, isBoolClass, isBoolSing, normalizeAtom, hnl]
  | undefined | null | boolean _ | number _ | str _ | listV _ | descV _ =>
      simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom, objT,
        tmovesV, isObjV, tagOf, isBoolClass, isBoolSing, normalizeAtom]

theorem frameTyped_kTestVar_pIsObj_present {sigs : SigTable} {r : Ty}
    {x : «String»} {v : JSValue} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x .pIsObj :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (isObjV v) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  simp only [checkSeq, testTypeP, split1_pIsObj_singleton hΓ, forkTC, List.foldl,
    mergeTC_noFlows] at h
  have hres : ∃ fb, checkSeq sigs r
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (isObjV v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      rest = TCResult.flows fb ∧ partialTerminal fb = Bool.true := by
    cases hres : checkSeq sigs r
        { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (isObjV v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest with
    | flows fb => exact ⟨fb, rfl, by rw [hres] at h; exact h⟩
    | reject s why => rw [hres] at h; exact h.elim
  obtain ⟨fb, hchk, hterm⟩ := hres
  have hle : worldLe
      { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.boolean (isObjV v)))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (isObjV v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) } :=
    ⟨rfl, envLe_shadow_same hΓ,
      stackLe_cons_intro (slotLe_refl _) (stackLe_refl _),
      envCov_shadow_same hΓ,
      stackCov_cons_intro (tyCov_refl _ _) (stackCov_refl _ _)⟩
  obtain ⟨fb', hchk', hterm'⟩ :=
    checkSeq_specialize_partial sigs r _ _ rest hsc hle hchk hterm
  rw [hchk']
  exact hterm'

theorem frameTyped_kTestVar_pIsObj_reject_unbound {sigs : SigTable} {r : Ty}
    {x : «String»} {rest : List Instr} {env : Env} {eval : List JSValue}
    {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = none) :
    frameTyped sigs η r ⟨.kTestVar x .pIsObj :: rest, env, eval, ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, testTypeP, split1, hΓ, forkTC]

theorem SR_kTestVar_pIsObj (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsObj) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x .pIsObj :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kTestVar_pIsObj_reject_unbound hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x .pIsObj) (v := .boolean (isObjV v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_pIsObj_present (hsc := hsc) hΓ
                  hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem frameTyped_kTestVar_shape_present {sigs : SigTable} {r : Ty}
    {p : Prim} {T : Ty} {f : JSValue → Bool} {x : «String»} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    {hsc : sigParamsClosed sigs}
    (hT : testTypeP p = some T)
    (hsplit : ∀ (Γ : TyEnv) (σ : List Ty), tyLookup Γ x = some [normalizeAtom η (typeOfV v)] →
      split1 x T { η := η, Γ := Γ, σ := σ }
        = [{ η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (f v))] :: σ }])
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x p :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (f v) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hstep : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      (.kTestVar x p :: rest)
      = checkSeq sigs r
        { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (f v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest := by
    cases p <;> simp only [testTypeP] at hT <;> cases hT <;>
      simp [checkSeq, testTypeP, hsplit _ _ hΓ, forkTC, List.foldl,
        mergeTC_noFlows]
  rw [hstep] at h
  have hres : ∃ fb, checkSeq sigs r
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (f v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      rest = TCResult.flows fb ∧ partialTerminal fb = Bool.true := by
    cases hres : checkSeq sigs r
        { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (f v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest with
    | flows fb => exact ⟨fb, rfl, by rw [hres] at h; exact h⟩
    | reject s why => rw [hres] at h; exact h.elim
  obtain ⟨fb, hchk, hterm⟩ := hres
  have hle : worldLe
      { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.boolean (f v)))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (f v))] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) } :=
    ⟨rfl, envLe_shadow_same hΓ,
      stackLe_cons_intro (slotLe_refl _) (stackLe_refl _),
      envCov_shadow_same hΓ,
      stackCov_cons_intro (tyCov_refl _ _) (stackCov_refl _ _)⟩
  obtain ⟨fb', hchk', hterm'⟩ :=
    checkSeq_specialize_partial sigs r _ _ rest hsc hle hchk hterm
  rw [hchk']
  exact hterm'

theorem frameTyped_kTestVar_shape_reject_unbound {sigs : SigTable} {r : Ty}
    {p : Prim} {T : Ty} {x : «String»} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»}
    (hT : testTypeP p = some T)
    (hΓ : tyLookup (envTyOf η env) x = none) :
    frameTyped sigs η r ⟨.kTestVar x p :: rest, env, eval, ret⟩ = False := by
  cases p <;> simp only [testTypeP] at hT <;> cases hT <;>
    simp [frameTyped, frameWorld, checkSeq, testTypeP, split1, hΓ, forkTC]

theorem SR_kTestVar_shape (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (p : Prim) (T : Ty) (f : JSValue → Bool) (x : «String») (s : FM) (r : Ty)
    (hT : testTypeP p = some T)
    (hsplit : ∀ (v : JSValue) (Γ : TyEnv) (σ : List Ty),
      tyLookup Γ x = some [normalizeAtom η (typeOfV v)] →
      split1 x T { η := η, Γ := Γ, σ := σ }
        = [{ η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (f v))] :: σ }])
    (hrun : ∀ (heap : Heap) (v : JSValue), applyPrim heap p v = JSValue.boolean (f v)) :
    SR_arm sigs reg η (.kTestVar x p) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f' fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f'
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x p :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kTestVar_shape_reject_unbound hT hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              rw [hrun heap v]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x p) (v := .boolean (f v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_shape_present (hsc := hsc) hT
                  (hsplit v) hΓ hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem SR_kTestVar_pIsU (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsU) s r :=
  SR_kTestVar_shape sigs reg η .pIsU [.anyValue .undef] isUndV x s r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => by
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isUndV, normalizeAtom]
      | undefined | null | boolean _ | number _ | str _ | obj _ | listV _
        | descV _ =>
          simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
            tmovesV, tagOf, isBoolClass, isBoolSing, isUndV, normalizeAtom])
    (by simp [applyPrim])

theorem SR_kTestVar_pIsNull (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsNull) s r :=
  SR_kTestVar_shape sigs reg η .pIsNull [.anyValue .null] isNullV x s r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => by
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isNullV, normalizeAtom]
      | undefined | null | boolean _ | number _ | str _ | obj _ | listV _
        | descV _ =>
          simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
            tmovesV, tagOf, isBoolClass, isBoolSing, isNullV, normalizeAtom])
    (by simp [applyPrim])

theorem SR_kTestVar_pNullOrUnd (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pNullOrUnd) s r :=
  SR_kTestVar_shape sigs reg η .pNullOrUnd
    [.anyValue .undef, .anyValue .null]
    (fun v => isUndV v || isNullV v) x s r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => by
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing,
          isUndV, isNullV, normalizeAtom]
      | undefined | null | boolean _ | number _ | str _ | obj _ | listV _
        | descV _ =>
          simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
            tmovesV, tagOf, isBoolClass, isBoolSing, isUndV, isNullV, normalizeAtom])
    (by simp [applyPrim])

theorem SR_kTestVar_pIsTrue (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsTrue) s r :=
  SR_kTestVar_shape sigs reg η .pIsTrue [.isValue (.boolean Bool.true)]
    (fun v => v == JSValue.boolean Bool.true) x s r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => by
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom]
      | boolean b =>
          cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy,
            removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom]
      | undefined | null | number _ | str _ | obj _ | listV _ | descV _ =>
          simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
            tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom])
    (by simp [applyPrim])

theorem SR_kTestVar_pIsFalse (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsFalse) s r :=
  SR_kTestVar_shape sigs reg η .pIsFalse [.isValue (.boolean Bool.false)]
    (fun v => v == JSValue.boolean Bool.false) x s r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => by
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom]
      | boolean b =>
          cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy,
            removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom]
      | undefined | null | number _ | str _ | obj _ | listV _ | descV _ =>
          simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
            tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom])
    (by simp [applyPrim])

theorem SR_kTestVar_pIsStr (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (sv : «String») (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x (.pIsStr sv)) s r :=
  SR_kTestVar_shape sigs reg η (.pIsStr sv) [.isValue (.str sv)]
    (fun v => v == JSValue.str sv) x s r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => by
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom]
      | str y =>
          by_cases hy : y = sv <;>
            simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
              tmovesV, tagOf, isBoolClass, isBoolSing, hy, normalizeAtom]
      | undefined | null | boolean _ | number _ | obj _ | listV _ | descV _ =>
          simp [split1, hΓ, typeOfV, meetTy, meetAtom, removeTy, removeAtom,
            tmovesV, tagOf, isBoolClass, isBoolSing, normalizeAtom])
    (by simp [applyPrim])

def isTypeResult (s : «String») (v : JSValue) : Bool :=
  if s = "Boolean" then
    match v with
    | .boolean _ => Bool.true
    | _ => Bool.false
  else if s = "Number" then
    match v with
    | .number _ => Bool.true
    | _ => Bool.false
  else if s = "String" then
    match v with
    | .str _ => Bool.true
    | _ => Bool.false
  else Bool.false

theorem split1_pIsType_singleton (s : «String») (v : JSValue)
    (Γ : TyEnv) (σ : List Ty) (x : «String»)
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    split1 x (typeMask s) { η := η, Γ := Γ, σ := σ }
      = [{ η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (isTypeResult s v))] :: σ }] := by
  by_cases h1 : s = "Boolean"
  · subst h1
    cases v with
    | compl b w => cases b <;> simp [split1, hΓ, typeOfV, typeMask, meetTy,
        meetAtom, removeTy, removeAtom, tmovesV, tagOf, isBoolClass,
        isBoolSing, isTypeResult, normalizeAtom]
    | undefined | null | number _ | str _ | obj _ | listV _ | descV _ =>
        simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
          removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isTypeResult, normalizeAtom]
    | boolean b =>
        cases b <;> simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom,
          removeTy, removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing,
          isTypeResult, normalizeAtom]
  · by_cases h2 : s = "Number"
    · subst h2
      cases v with
      | compl b w => cases b <;> simp [split1, hΓ, typeOfV, typeMask, meetTy,
          meetAtom, removeTy, removeAtom, tmovesV, tagOf, isBoolClass,
          isBoolSing, isTypeResult, normalizeAtom]
      | undefined | null | boolean _ | str _ | obj _ | listV _ | descV _ =>
          simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
            removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isTypeResult, normalizeAtom]
      | number n =>
          simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
            removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isTypeResult, normalizeAtom]
    · by_cases h3 : s = "String"
      · subst h3
        cases v with
        | compl b w => cases b <;> simp [split1, hΓ, typeOfV, typeMask, meetTy,
            meetAtom, removeTy, removeAtom, tmovesV, tagOf, isBoolClass,
            isBoolSing, isTypeResult, normalizeAtom]
        | undefined | null | boolean _ | number _ | obj _ | listV _ | descV _ =>
            simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
              removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isTypeResult, normalizeAtom]
        | str y =>
            simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
              removeAtom, tmovesV, tagOf, isBoolClass, isBoolSing, isTypeResult, normalizeAtom]
      · cases v with
        | compl b w => cases b <;>
            simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
              removeAtom, tagOf, isBoolClass, isTypeResult, h1, h2, h3, normalizeAtom]
        | undefined | null | boolean _ | number _ | str _ | obj _ | listV _
          | descV _ =>
            simp [split1, hΓ, typeOfV, typeMask, meetTy, meetAtom, removeTy,
              removeAtom, tagOf, isBoolClass, isTypeResult, h1, h2, h3, normalizeAtom]

theorem applyPrim_pIsType_eq (s : «String») (heap : Heap) (v : JSValue) :
    applyPrim heap (.pIsType s) v = .boolean (isTypeResult s v) := by
  simp only [applyPrim]
  split <;> simp_all [isTypeResult] <;> try rfl

theorem SR_kTestVar_pIsType (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (s : «String») (x : «String») (st : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x (.pIsType s)) st r :=
  SR_kTestVar_shape sigs reg η (.pIsType s) (typeMask s)
    (isTypeResult s) x st r
    (by simp [testTypeP])
    (fun v Γ σ hΓ => split1_pIsType_singleton s v Γ σ x hΓ)
    (applyPrim_pIsType_eq s)

def isCompletionResult (v : JSValue) : Bool :=
  match v with
  | .compl _ _ => Bool.true
  | _ => Bool.false

theorem applyPrim_pIsCompletion_eq (heap : Heap) (v : JSValue) :
    applyPrim heap .pIsCompletion v = .boolean (isCompletionResult v) := by
  cases v <;> simp [applyPrim, isCompletionResult]

theorem frameTyped_kTestVar_pIsCompletion_present {sigs : SigTable} {r : Ty}
    {x : «String»} {v : JSValue} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x .pIsCompletion :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (isCompletionResult v) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  simp only [checkSeq, testTypeP, hΓ] at h
  exact frameTyped_pushRefine (ret := ret) hsc (T := [.anyValue .bool])
    (slotLe_bool_result η _)
    (atomCov_single atomCov_boolSing_class) h

theorem frameTyped_kTestVar_pIsCompletion_reject_unbound {sigs : SigTable}
    {r : Ty} {x : «String»} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = none) :
    frameTyped sigs η r ⟨.kTestVar x .pIsCompletion :: rest, env, eval, ret⟩
      = False := by
  simp [frameTyped, frameWorld, checkSeq, testTypeP, hΓ]

theorem SR_kTestVar_pIsCompletion (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsCompletion) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x .pIsCompletion :: stmts, env, eval, ret⟩ :=
                hpre.2.2.2.1.1
              rw [frameTyped_kTestVar_pIsCompletion_reject_unbound hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              rw [applyPrim_pIsCompletion_eq heap v]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x .pIsCompletion) (v := .boolean (isCompletionResult v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_pIsCompletion_present (hsc := hsc) hΓ
                  hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

def normalResult (v : JSValue) : Bool :=
  match v with
  | .compl Bool.false _ => Bool.true
  | _ => Bool.false

def normalDec : VTy → Bool :=
  fun a =>
    match a with
    | .complN _ => Bool.true
    | _ => Bool.false

theorem primDecide_pIsNormalC_eq :
    primDecide .pIsNormalC = some normalDec := rfl

theorem applyPrim_pIsNormalC_eq (heap : Heap) (v : JSValue) :
    applyPrim heap .pIsNormalC v = .boolean (normalResult v) := by
  cases v with
  | compl b w => cases b <;> simp [applyPrim, normalResult]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ | descV _ =>
      simp [applyPrim, normalResult]

theorem splitP1_pIsNormal_machine {Γ : TyEnv} {x : «String»} {v : JSValue}
    {σ : List Ty}
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (normalResult v))] :: σ }
      ∈ splitP1 x normalDec { η := η, Γ := Γ, σ := σ } := by
  cases v with
  | compl b w =>
      cases b <;> simp [splitP1, splitP1At, hΓ, typeOfV, normalDec,
        normalResult, normalizeAtom]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _
    | descV _ =>
      simp [splitP1, splitP1At, hΓ, typeOfV, normalDec, normalResult, normalizeAtom]

theorem frameTyped_kTestVar_pIsNormalC_present {sigs : SigTable} {r : Ty}
    {x : «String»} {v : JSValue} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x .pIsNormalC :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (normalResult v) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  simp only [checkSeq, primDecide_pIsNormalC_eq] at h
  have hmem := splitP1_pIsNormal_machine (Γ := envTyOf η env)
    (σ := eval.map (fun y => [normalizeAtom η (typeOfV y)])) hΓ
  have hne : splitP1 x normalDec
      { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) } ≠ [] := by
    intro hnil
    rw [hnil] at hmem
    cases hmem
  cases hfork : forkTC (Instr.kTestVar x Prim.pIsNormalC)
      (splitP1 x normalDec
        { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) })
      (fun u => checkSeq sigs r u rest) with
  | flows fb =>
      have hterm0 : partialTerminal fb = Bool.true := by
        rw [hfork] at h; exact h
      cases hws : splitP1 x normalDec
          { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) } with
      | nil => exact absurd hws hne
      | cons u0 us =>
          rw [hws] at hfork hmem
          have hfold : (u0 :: us).foldl
              (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows
            = TCResult.flows fb := by
            simpa [forkTC] using hfork
          obtain ⟨fbm, hchk⟩ :=
            fold_all_flows (J := fun u => checkSeq sigs r u rest) (u0 :: us) fb
              hfold
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (normalResult v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              hmem
          have hfall : fbm.falls = [] :=
            fold_falls_nil (J := fun u => checkSeq sigs r u rest)
              (u0 :: us) fb hfold hterm0
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (normalResult v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              hmem fbm hchk
          have htermm : partialTerminal fbm = Bool.true := by
            simp [partialTerminal, hfall]
          have hle : worldLe
              { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.boolean (normalResult v)))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (normalResult v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) } :=
            ⟨rfl, envLe_shadow_same hΓ,
      stackLe_cons_intro (slotLe_refl _) (stackLe_refl _),
      envCov_shadow_same hΓ,
      stackCov_cons_intro (tyCov_refl _ _) (stackCov_refl _ _)⟩
          obtain ⟨fb', hchk', hterm'⟩ :=
            checkSeq_specialize_partial sigs r _ _ rest hsc hle hchk htermm
          simp only [typeOfV, normalizeAtom] at hchk' ⊢
          rw [hchk']
          exact hterm'
  | reject s why => rw [hfork] at h; exact h.elim

theorem frameTyped_kTestVar_pIsNormalC_reject_unbound {sigs : SigTable}
    {r : Ty} {x : «String»} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = none) :
    frameTyped sigs η r ⟨.kTestVar x .pIsNormalC :: rest, env, eval, ret⟩
      = False := by
  simp [frameTyped, frameWorld, checkSeq, primDecide_pIsNormalC_eq, splitP1,
    hΓ, forkTC]

theorem SR_kTestVar_pIsNormalC (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsNormalC) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x .pIsNormalC :: stmts, env, eval, ret⟩ :=
                hpre.2.2.2.1.1
              rw [frameTyped_kTestVar_pIsNormalC_reject_unbound hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              rw [applyPrim_pIsNormalC_eq heap v]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x .pIsNormalC) (v := .boolean (normalResult v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_pIsNormalC_present (hsc := hsc) hΓ
                  hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

def throwResult (v : JSValue) : Bool :=
  match v with
  | .compl Bool.true _ => Bool.true
  | _ => Bool.false

def throwDec : VTy → Bool :=
  fun a =>
    match a with
    | .complT => Bool.true
    | _ => Bool.false

theorem primDecide_pIsThrowC_eq :
    primDecide .pIsThrowC = some throwDec := rfl

theorem applyPrim_pIsThrowC_eq (heap : Heap) (v : JSValue) :
    applyPrim heap .pIsThrowC v = .boolean (throwResult v) := by
  cases v with
  | compl b w => cases b <;> simp [applyPrim, throwResult]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ | descV _ =>
      simp [applyPrim, throwResult]

theorem splitP1_pIsThrow_machine {Γ : TyEnv} {x : «String»} {v : JSValue}
    {σ : List Ty}
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (throwResult v))] :: σ }
      ∈ splitP1 x throwDec { η := η, Γ := Γ, σ := σ } := by
  cases v with
  | compl b w =>
      cases b <;> simp [splitP1, splitP1At, hΓ, typeOfV, throwDec,
        throwResult, normalizeAtom]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _
    | descV _ =>
      simp [splitP1, splitP1At, hΓ, typeOfV, throwDec, throwResult, normalizeAtom]

theorem frameTyped_kTestVar_pIsThrowC_present {sigs : SigTable} {r : Ty}
    {x : «String»} {v : JSValue} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x .pIsThrowC :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (throwResult v) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  simp only [checkSeq, primDecide_pIsThrowC_eq] at h
  have hmem := splitP1_pIsThrow_machine (Γ := envTyOf η env)
    (σ := eval.map (fun y => [normalizeAtom η (typeOfV y)])) hΓ
  have hne : splitP1 x throwDec
      { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) } ≠ [] := by
    intro hnil
    rw [hnil] at hmem
    cases hmem
  cases hfork : forkTC (Instr.kTestVar x Prim.pIsThrowC)
      (splitP1 x throwDec
        { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) })
      (fun u => checkSeq sigs r u rest) with
  | flows fb =>
      have hterm0 : partialTerminal fb = Bool.true := by
        rw [hfork] at h; exact h
      cases hws : splitP1 x throwDec
          { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) } with
      | nil => exact absurd hws hne
      | cons u0 us =>
          rw [hws] at hfork hmem
          have hfold : (u0 :: us).foldl
              (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows
            = TCResult.flows fb := by
            simpa [forkTC] using hfork
          obtain ⟨fbm, hchk⟩ :=
            fold_all_flows (J := fun u => checkSeq sigs r u rest) (u0 :: us) fb
              hfold
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (throwResult v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              hmem
          have hfall : fbm.falls = [] :=
            fold_falls_nil (J := fun u => checkSeq sigs r u rest)
              (u0 :: us) fb hfold hterm0
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (throwResult v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              hmem fbm hchk
          have htermm : partialTerminal fbm = Bool.true := by
            simp [partialTerminal, hfall]
          have hle : worldLe
              { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.boolean (throwResult v)))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (throwResult v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) } :=
            ⟨rfl, envLe_shadow_same hΓ,
      stackLe_cons_intro (slotLe_refl _) (stackLe_refl _),
      envCov_shadow_same hΓ,
      stackCov_cons_intro (tyCov_refl _ _) (stackCov_refl _ _)⟩
          obtain ⟨fb', hchk', hterm'⟩ :=
            checkSeq_specialize_partial sigs r _ _ rest hsc hle hchk htermm
          simp only [typeOfV, normalizeAtom] at hchk' ⊢
          rw [hchk']
          exact hterm'
  | reject s why => rw [hfork] at h; exact h.elim

theorem frameTyped_kTestVar_pIsThrowC_reject_unbound {sigs : SigTable}
    {r : Ty} {x : «String»} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = none) :
    frameTyped sigs η r ⟨.kTestVar x .pIsThrowC :: rest, env, eval, ret⟩
      = False := by
  simp [frameTyped, frameWorld, checkSeq, primDecide_pIsThrowC_eq, splitP1,
    hΓ, forkTC]

theorem SR_kTestVar_pIsThrowC (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pIsThrowC) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x .pIsThrowC :: stmts, env, eval, ret⟩ :=
                hpre.2.2.2.1.1
              rw [frameTyped_kTestVar_pIsThrowC_reject_unbound hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              rw [applyPrim_pIsThrowC_eq heap v]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x .pIsThrowC) (v := .boolean (throwResult v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_pIsThrowC_present (hsc := hsc) hΓ
                  hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem frameTyped_kTestVar_plainBool {sigs : SigTable} {r : Ty}
    {p : Prim} {x : «String»} {b : Bool}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    {hsc : sigParamsClosed sigs}
    (hstep : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
      (.kTestVar x p :: rest)
      = checkSeq sigs r
        { η := η, Γ := envTyOf η env, σ := [.anyValue .bool] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest)
    (h : frameTyped sigs η r ⟨.kTestVar x p :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean b :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  rw [hstep] at h
  exact frameTyped_pushRefine (ret := ret) hsc (T := [.anyValue .bool])
    (slotLe_bool_result η b) (atomCov_single atomCov_boolSing_class) h

theorem SR_kTestVar_plainBool (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (p : Prim) (x : «String») (s : FM) (r : Ty)
    (hsome : ∀ (rd : Ty) (v : JSValue) (env : Env) (eval : List JSValue)
        (rest : List Instr),
      tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] →
      checkSeq sigs rd
        { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        (.kTestVar x p :: rest)
      = checkSeq sigs rd
        { η := η, Γ := envTyOf η env, σ := [.anyValue .bool] :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        rest)
    (hnone : ∀ (rd : Ty) (env : Env) (eval : List JSValue)
        (rest : List Instr),
      tyLookup (envTyOf η env) x = none →
      checkSeq sigs rd
        { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
        (.kTestVar x p :: rest)
      = TCResult.reject (.kTestVar x p) "unbound variable")
    (hrun : ∀ (heap : Heap) (v : JSValue),
      ∃ b, applyPrim heap p v = JSValue.boolean b) :
    SR_arm sigs reg η (.kTestVar x p) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              exfalso
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x p :: stmts, env, eval, ret⟩ := hpre.2.2.2.1.1
              simp only [frameTyped, frameWorld] at h1
              rw [hnone (sigRetTy sigs ret) env eval stmts hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              obtain ⟨b, hb⟩ := hrun heap v
              simp only [fstep, hl] at ⊢
              rw [hb]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x p) (v := .boolean b)
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_plainBool (hsc := hsc)
                  (hstep := hsome (sigRetTy sigs ret) v env eval stmts hΓ)
                  hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem SR_kTestVar_pHasCall (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pHasCall) s r :=
  SR_kTestVar_plainBool sigs reg η .pHasCall x s r
    (fun _ _ _ _ _ hΓ => by simp [checkSeq, testTypeP, hΓ])
    (fun _ _ _ _ hΓ => by simp [checkSeq, testTypeP, hΓ])
    (fun heap v => ⟨hasCallV heap v, by simp [applyPrim]⟩)

theorem SR_kTestVar_pHasCtor (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x .pHasCtor) s r :=
  SR_kTestVar_plainBool sigs reg η .pHasCtor x s r
    (fun _ _ _ _ _ hΓ => by simp [checkSeq, testTypeP, hΓ])
    (fun _ _ _ _ hΓ => by simp [checkSeq, testTypeP, hΓ])
    (fun heap v => ⟨hasCtorV heap v, by simp [applyPrim]⟩)

theorem SR_kTestVar_pHasField (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (nm : «String») (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x (.pHasField nm)) s r :=
  SR_kTestVar_plainBool sigs reg η (.pHasField nm) x s r
    (fun _ _ _ _ _ hΓ => by simp [checkSeq, testTypeP, hΓ])
    (fun _ _ _ _ hΓ => by simp [checkSeq, testTypeP, hΓ])
    (fun _ v => by cases v <;> simp [applyPrim])

theorem SR_kTestVar_pPred_unknown (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (f : «String») (b : Bool) (x : «String») (s : FM) (r : Ty)
    (hf : predDecide η f = none) :
    SR_arm sigs reg η (.kTestVar x (.pPred f b)) s r :=
  SR_kTestVar_plainBool sigs reg η (.pPred f b) x s r
    (fun _ _ _ _ _ hΓ => by simp [checkSeq, hf, hΓ])
    (fun _ _ _ _ hΓ => by simp [checkSeq, hf, hΓ])
    (fun _ v => by
      by_cases h1 : f = "IsDataDescriptor"
      · subst h1; simp [predDecide] at hf
      · by_cases h2 : f = "IsAccessorDescriptor"
        · subst h2; simp [predDecide] at hf
        · by_cases h3 : f = "IsCallable"
          · subst h3; simp [predDecide] at hf
          · simp [applyPrim, h1, h2, h3])

theorem frameTyped_kTestVar_pPred_present {sigs : SigTable} {r : Ty}
    {f : «String»} {b : Bool} {dec : VTy → Bool}
    {g : JSValue → Bool} {x : «String»} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    {hsc : sigParamsClosed sigs}
    (hdec : predDecide η f = some dec)
    (hmem : ∀ (Γ : TyEnv) (σ : List Ty), tyLookup Γ x = some [normalizeAtom η (typeOfV v)] →
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (g v))] :: σ }
      ∈ splitP1Und x b dec
        { η := η, Γ := Γ, σ := σ })
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x (.pPred f b) :: rest, env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (g v) :: eval, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  simp only [checkSeq, hdec] at h
  have hmem0 := hmem (Γ := envTyOf η env)
    (σ := eval.map (fun y => [normalizeAtom η (typeOfV y)])) hΓ
  have hne : splitP1Und x b dec
      { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) } ≠ [] := by
    intro hnil
    rw [hnil] at hmem0
    cases hmem0
  cases hfork : forkTC (Instr.kTestVar x (Prim.pPred f b))
      (splitP1Und x b dec
        { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) })
      (fun u => checkSeq sigs r u rest) with
  | flows fb =>
      have hterm0 : partialTerminal fb = Bool.true := by
        rw [hfork] at h; exact h
      cases hws : splitP1Und x b dec
          { η := η, Γ := envTyOf η env, σ := eval.map (fun y => [normalizeAtom η (typeOfV y)]) } with
      | nil => exact absurd hws hne
      | cons u0 us =>
          rw [hws] at hfork hmem0
          have hfold : (u0 :: us).foldl
              (fun acc u => mergeTC acc (checkSeq sigs r u rest)) noFlows
            = TCResult.flows fb := by
            simpa [forkTC] using hfork
          obtain ⟨fbm, hchk⟩ :=
            fold_all_flows (J := fun u => checkSeq sigs r u rest) (u0 :: us) fb
              hfold
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (g v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              hmem0
          have hfall : fbm.falls = [] :=
            fold_falls_nil (J := fun u => checkSeq sigs r u rest)
              (u0 :: us) fb hfold hterm0
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (g v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              hmem0 fbm hchk
          have htermm : partialTerminal fbm = Bool.true := by
            simp [partialTerminal, hfall]
          have hle : worldLe
              { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.boolean (g v)))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) }
              { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: envTyOf η env, σ := [.isValue (.boolean (g v))]
                  :: eval.map (fun y => [normalizeAtom η (typeOfV y)]) } :=
            ⟨rfl, envLe_shadow_same hΓ,
      stackLe_cons_intro (slotLe_refl _) (stackLe_refl _),
      envCov_shadow_same hΓ,
      stackCov_cons_intro (tyCov_refl _ _) (stackCov_refl _ _)⟩
          obtain ⟨fb', hchk', hterm'⟩ :=
            checkSeq_specialize_partial sigs r _ _ rest hsc hle hchk htermm
          simp only [typeOfV, normalizeAtom] at hchk' ⊢
          rw [hchk']
          exact hterm'
  | reject s why => rw [hfork] at h; exact h.elim

theorem SR_kTestVar_pPred_split (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (f : «String») (b : Bool) (dec : VTy → Bool)
    (g : JSValue → Bool) (x : «String») (s : FM) (r : Ty)
    (hdec : predDecide η f = some dec)
    (hmem : ∀ (v : JSValue) (Γ : TyEnv) (σ : List Ty),
      tyLookup Γ x = some [normalizeAtom η (typeOfV v)] →
      { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (g v))] :: σ }
      ∈ splitP1Und x b dec
        { η := η, Γ := Γ, σ := σ })
    (hrun : ∀ (heap : Heap) (v : JSValue),
      applyPrim heap (.pPred f b) v = JSValue.boolean (g v)) :
    SR_arm sigs reg η (.kTestVar x (.pPred f b)) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f' fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f'
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              exfalso
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x (.pPred f b) :: stmts, env, eval, ret⟩ :=
                hpre.2.2.2.1.1
              simp only [frameTyped, frameWorld, checkSeq, hdec, splitP1Und,
                hΓ, forkTC] at h1
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              rw [hrun heap v]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x (.pPred f b)) (v := .boolean (g v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_pPred_present (hsc := hsc) hdec
                  (hmem v) hΓ hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

def dataPredResult (v : JSValue) : Bool :=
  match v with
  | .descV (.mk value writable _ _ _ _) =>
      value.isSome || writable.isSome
  | _ => Bool.false

def dataPredDec : VTy → Bool :=
  fun a =>
    match a with
    | .desc fs => fs.any (fun fld => fData.contains fld)
    | _ => Bool.false

theorem predDecide_data (η : HeapCallableTy) :
    predDecide η "IsDataDescriptor" = some dataPredDec := rfl

theorem applyPrim_pPred_data (heap : Heap) (b : Bool) (v : JSValue) :
    applyPrim heap (.pPred "IsDataDescriptor" b) v
      = .boolean (b == dataPredResult v) := by
  cases v with
  | compl abrupt w =>
      cases abrupt <;> cases b <;> simp [applyPrim, dataPredResult]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ =>
      cases b <;> simp [applyPrim, dataPredResult]
  | descV d =>
      cases d with
      | mk value writable getter setter enumerable configurable =>
          cases b <;> simp [applyPrim, dataPredResult]

theorem field_value_eq_self :
    (Field.value == Field.value) = Bool.true := rfl
theorem field_writable_eq_self :
    (Field.writable == Field.writable) = Bool.true := rfl

theorem field_getter_ne_value :
    (Field.getter == Field.value) = Bool.false := rfl
theorem field_getter_ne_writable :
    (Field.getter == Field.writable) = Bool.false := rfl
theorem field_setter_ne_value :
    (Field.setter == Field.value) = Bool.false := rfl
theorem field_setter_ne_writable :
    (Field.setter == Field.writable) = Bool.false := rfl
theorem field_enumerable_ne_value :
    (Field.enumerable == Field.value) = Bool.false := rfl
theorem field_enumerable_ne_writable :
    (Field.enumerable == Field.writable) = Bool.false := rfl
theorem field_configurable_ne_value :
    (Field.configurable == Field.value) = Bool.false := rfl
theorem field_configurable_ne_writable :
    (Field.configurable == Field.writable) = Bool.false := rfl

theorem fieldsOf_data_eq (value : Option JSValue)
    (writable enumerable configurable : Option Bool)
    (getter setter : Option Nat) :
    (fieldsOf (Descriptor.mk value writable getter setter enumerable
        configurable)).any (fun fld => fData.contains fld)
      = (value.isSome || writable.isSome) := by
  cases value <;> cases writable <;> cases getter <;> cases setter <;>
    cases enumerable <;> cases configurable <;>
      simp [fieldsOf, fData, field_value_eq_self,
        field_writable_eq_self, field_getter_ne_value,
        field_getter_ne_writable, field_setter_ne_value,
        field_setter_ne_writable, field_enumerable_ne_value,
        field_enumerable_ne_writable, field_configurable_ne_value,
        field_configurable_ne_writable]

theorem splitP1Und_of_splitP1 {x : «String»} {b : Bool} {dec : VTy → Bool}
    {w : World} {u : World}
    (h : u ∈ splitP1 x (fun a => dec a == b) w) :
    u ∈ splitP1Und x b dec w := by
  cases hl : tyLookup w.Γ x with
  | none =>
      simp only [splitP1, splitP1Und, hl] at h ⊢
      cases h
  | some S =>
      simp only [splitP1, splitP1Und, hl, List.mem_flatMap] at h ⊢
      obtain ⟨a, ha, hu⟩ := h
      refine ⟨a, ha, ?_⟩
      cases a with
      | anyValue c =>
          cases c with
          | desc =>
              cases hb : dec (VTy.anyValue Ctor.desc) with
              | false =>
                  simp only [splitP1Und, splitP1At, hb, reduceIte, beq_iff_eq] at hu ⊢
                  cases b with
                  | false => simp_all
                  | true => simp_all
              | true =>
                  simp only [splitP1Und, splitP1At, hb, reduceIte, beq_iff_eq] at hu ⊢
                  cases b with
                  | false => simp_all
                  | true => simp_all
          | undef | null | bool | num | str | obj _ | list =>
              rw [splitP1At] at hu ⊢
              exact hu
      | complN _ | complT | isValue _ | desc _ | notPresent =>
          rw [splitP1At] at hu ⊢
          exact hu

theorem splitP1_pPred_data_machine (b : Bool) {Γ : TyEnv} {x : «String»}
    {v : JSValue} {σ : List Ty}
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (b == dataPredResult v))] :: σ }
      ∈ splitP1Und x b dataPredDec
        { η := η, Γ := Γ, σ := σ } := by
  refine splitP1Und_of_splitP1 ?_

  cases v with
  | compl b' w =>
      cases b' <;> cases b <;>
        simp [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, dataPredDec,
          dataPredResult, normalizeAtom, reduceIte, beq_iff_eq]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ =>
      cases b <;>
        simp [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, dataPredDec,
          dataPredResult, normalizeAtom, reduceIte, beq_iff_eq]
  | descV d =>
      cases d with
      | mk value writable getter setter enumerable configurable =>
          simp only [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, dataPredDec,
            dataPredResult, normalizeAtom]
          have hd := fieldsOf_data_eq value writable enumerable configurable
            getter setter
          simp [fieldsOf, fData, fAcc, List.flatMap, splitP1At, hd, reduceIte,
            beq_iff_eq]
          cases value <;> cases writable <;> cases getter <;> cases setter <;>
            cases enumerable <;> cases configurable <;> cases b <;> simp

theorem SR_kTestVar_pPred_data (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (b : Bool) (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x (.pPred "IsDataDescriptor" b)) s r :=
  SR_kTestVar_pPred_split sigs reg η "IsDataDescriptor" b dataPredDec
    (fun v => b == dataPredResult v) x s r
    (predDecide_data η)
    (fun _ Γ σ hΓ => splitP1_pPred_data_machine b hΓ)
    (fun heap v => applyPrim_pPred_data heap b v)

def accPredResult (v : JSValue) : Bool :=
  match v with
  | .descV (.mk _ _ getter setter _ _) =>
      getter.isSome || setter.isSome
  | _ => Bool.false

def accPredDec : VTy → Bool :=
  fun a =>
    match a with
    | .desc fs => fs.any (fun fld => fAcc.contains fld)
    | _ => Bool.false

theorem predDecide_acc (η : HeapCallableTy) :
    predDecide η "IsAccessorDescriptor" = some accPredDec := rfl

theorem applyPrim_pPred_acc (heap : Heap) (b : Bool) (v : JSValue) :
    applyPrim heap (.pPred "IsAccessorDescriptor" b) v
      = .boolean (b == accPredResult v) := by
  cases v with
  | compl abrupt w =>
      cases abrupt <;> cases b <;> simp [applyPrim, accPredResult]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ =>
      cases b <;> simp [applyPrim, accPredResult]
  | descV d =>
      cases d with
      | mk value writable getter setter enumerable configurable =>
          cases b <;> simp [applyPrim, accPredResult]

theorem field_getter_eq_self :
    (Field.getter == Field.getter) = Bool.true := rfl
theorem field_setter_eq_self :
    (Field.setter == Field.setter) = Bool.true := rfl

theorem field_value_ne_getter :
    (Field.value == Field.getter) = Bool.false := rfl
theorem field_value_ne_setter :
    (Field.value == Field.setter) = Bool.false := rfl
theorem field_writable_ne_getter :
    (Field.writable == Field.getter) = Bool.false := rfl
theorem field_writable_ne_setter :
    (Field.writable == Field.setter) = Bool.false := rfl
theorem field_enumerable_ne_getter :
    (Field.enumerable == Field.getter) = Bool.false := rfl
theorem field_enumerable_ne_setter :
    (Field.enumerable == Field.setter) = Bool.false := rfl
theorem field_configurable_ne_getter :
    (Field.configurable == Field.getter) = Bool.false := rfl
theorem field_configurable_ne_setter :
    (Field.configurable == Field.setter) = Bool.false := rfl

theorem fieldsOf_acc_eq (value : Option JSValue)
    (writable enumerable configurable : Option Bool)
    (getter setter : Option Nat) :
    (fieldsOf (Descriptor.mk value writable getter setter enumerable
        configurable)).any (fun fld => fAcc.contains fld)
      = (getter.isSome || setter.isSome) := by
  cases value <;> cases writable <;> cases getter <;> cases setter <;>
    cases enumerable <;> cases configurable <;>
      simp [fieldsOf, fAcc, field_getter_eq_self,
        field_setter_eq_self, field_value_ne_getter,
        field_value_ne_setter, field_writable_ne_getter,
        field_writable_ne_setter, field_enumerable_ne_getter,
        field_enumerable_ne_setter, field_configurable_ne_getter,
        field_configurable_ne_setter]

theorem splitP1_pPred_acc_machine (b : Bool) {Γ : TyEnv} {x : «String»}
    {v : JSValue} {σ : List Ty}
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (b == accPredResult v))] :: σ }
      ∈ splitP1Und x b accPredDec
        { η := η, Γ := Γ, σ := σ } := by
  refine splitP1Und_of_splitP1 ?_

  cases v with
  | compl b' w =>
      cases b' <;> cases b <;>
        simp [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, accPredDec,
          accPredResult, normalizeAtom, reduceIte, beq_iff_eq]
  | undefined | null | boolean _ | number _ | str _ | obj _ | listV _ =>
      cases b <;>
        simp [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, accPredDec,
          accPredResult, normalizeAtom, reduceIte, beq_iff_eq]
  | descV d =>
      cases d with
      | mk value writable getter setter enumerable configurable =>
          simp only [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, accPredDec,
            accPredResult, normalizeAtom]
          have hd := fieldsOf_acc_eq value writable enumerable configurable
            getter setter
          simp [fieldsOf, fData, fAcc, List.flatMap, splitP1At, hd]
          cases getter <;> cases setter <;> cases enumerable <;> cases configurable <;> cases b <;> simp

theorem SR_kTestVar_pPred_acc (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (b : Bool) (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x (.pPred "IsAccessorDescriptor" b)) s r :=
  SR_kTestVar_pPred_split sigs reg η "IsAccessorDescriptor" b accPredDec
    (fun v => b == accPredResult v) x s r
    (predDecide_acc η)
    (fun _ Γ σ hΓ => splitP1_pPred_acc_machine b hΓ)
    (fun heap v => applyPrim_pPred_acc heap b v)

theorem applyPrim_pPred_callable (heap : Heap) (b : Bool) (v : JSValue) :
    applyPrim heap (.pPred "IsCallable" b) v
      = .boolean (b == hasCallV heap v) := by
  cases v with
  | obj loc =>
      cases hobj : heap loc with
      | none => simp [applyPrim, hasCallV, hobj]
      | some o =>
          cases o.kind <;> simp [applyPrim, hasCallV, hobj]
  | undefined | null | boolean _ | number _ | str _ | listV _ | descV _
    | compl _ _ =>
      simp [applyPrim, hasCallV]

theorem hasCallV_obj (heap : Heap) (loc : Nat) :
    hasCallV heap (JSValue.obj loc) = runtimeCallable heap loc := by
  simp only [hasCallV, runtimeCallable]
  cases heap loc with
  | none => rfl
  | some o => cases o.kind <;> rfl

theorem splitP1_pPred_callable_obj (heap : Heap) (b : Bool)
    {Γ : TyEnv} {x : «String»} {loc : Nat} {σ : List Ty}
    (hheap : heapCallabilityOk heap η)
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV (JSValue.obj loc))]) :
    { η := η, Γ := (x, [normalizeAtom η (typeOfV (JSValue.obj loc))]) :: Γ, σ := [.isValue (.boolean (b == hasCallV heap (JSValue.obj loc)))] :: σ }
      ∈ splitP1 x (fun a => isCallableAtom η a == b)
        { η := η, Γ := Γ, σ := σ } := by
  have hloc : η loc = hasCallV heap (JSValue.obj loc) := by
    rw [hheap loc, hasCallV_obj]
  cases hb : b == hasCallV heap (JSValue.obj loc)
  · have hnb : ¬ b = hasCallV heap (JSValue.obj loc) := by
      intro h
      rw [h] at hb
      simp at hb
    have hnb' : ¬ η loc = b := by
      rw [hloc]
      exact fun h => hnb h.symm
    simp [splitP1, splitP1At, hΓ, typeOfV, isCallableAtom,
      normalizeAtom, hloc, hnb', hb]
    first
      | rfl
      | exact fun h => hnb h.symm
  · have hb' : η loc = b := by
      rw [hloc]
      simp only [beq_iff_eq] at hb
      exact hb.symm
    simp [splitP1, splitP1At, hΓ, typeOfV, isCallableAtom,
      normalizeAtom, hloc, hb', hb]
    first
      | rfl
      | (rw [← hloc, hb'])

theorem splitP1_pPred_callable_machine (heap : Heap) (b : Bool)
    {Γ : TyEnv} {x : «String»} {v : JSValue} {σ : List Ty}
    (hheap : heapCallabilityOk heap η)
    (hΓ : tyLookup Γ x = some [normalizeAtom η (typeOfV v)]) :
    { η := η, Γ := (x, [normalizeAtom η (typeOfV v)]) :: Γ, σ := [.isValue (.boolean (b == hasCallV heap v))] :: σ }
      ∈ splitP1Und x b (isCallableAtom η)
        { η := η, Γ := Γ, σ := σ } := by
  refine splitP1Und_of_splitP1 ?_

  cases v with
  | obj loc => exact splitP1_pPred_callable_obj (σ := σ) heap b hheap hΓ
  | compl abrupt w =>
      cases abrupt <;> cases b <;>
        simp [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, isCallableAtom,
          hasCallV, normalizeAtom, reduceIte, beq_iff_eq]
  | undefined | null | boolean _ | number _ | str _ | listV _ | descV _ =>
      cases b <;>
        simp [splitP1, splitP1Und, splitP1At, hΓ, typeOfV, isCallableAtom,
          hasCallV, normalizeAtom, reduceIte, beq_iff_eq]

theorem frameTyped_kTestVar_pPred_callable_present {sigs : SigTable}
    {r : Ty} {heap : Heap} {b : Bool} {x : «String»} {v : JSValue}
    {rest : List Instr} {env : Env} {eval : List JSValue} {ret : «String»}
    {hsc : sigParamsClosed sigs}
    (hheap : heapCallabilityOk heap η)
    (hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)])
    (h : frameTyped sigs η r ⟨.kTestVar x (.pPred "IsCallable" b) :: rest,
        env, eval, ret⟩) :
    frameTyped sigs η r ⟨rest, env, .boolean (b == hasCallV heap v) :: eval,
        ret⟩ :=
  frameTyped_kTestVar_pPred_present (hsc := hsc)
    (f := "IsCallable") (b := b) (dec := isCallableAtom η)
    (g := fun y => b == hasCallV heap y) (x := x) (v := v)
    (rest := rest) (env := env) (eval := eval) (ret := ret) rfl
    (fun Γ σ hlookup => splitP1_pPred_callable_machine heap b hheap hlookup)
      hΓ h

theorem frameTyped_kTestVar_pPred_callable_reject_unbound {sigs : SigTable}
    {r : Ty} {b : Bool} {x : «String»} {rest : List Instr} {env : Env}
    {eval : List JSValue} {ret : «String»}
    (hΓ : tyLookup (envTyOf η env) x = none) :
    frameTyped sigs η r ⟨.kTestVar x (.pPred "IsCallable" b) :: rest,
        env, eval, ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, predDecide, splitP1Und, hΓ, forkTC]

theorem SR_kTestVar_pPred_callable (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (b : Bool) (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kTestVar x (.pPred "IsCallable" b)) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre ⊢
          cases hl : lookup env x with
          | none =>
              have hΓ : tyLookup (envTyOf η env) x = none := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_none] at hbridge
                exact hbridge.symm
              exfalso
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kTestVar x (.pPred "IsCallable" b) :: stmts, env, eval,
                      ret⟩ := hpre.2.2.2.1.1
              rw [frameTyped_kTestVar_pPred_callable_reject_unbound hΓ] at h1
              exact h1.elim
          | some v =>
              have hΓ : tyLookup (envTyOf η env) x = some [normalizeAtom η (typeOfV v)] := by
                have hbridge := envTyOf_lookup η env x
                simp only [hl, Option.map_some] at hbridge
                exact hbridge.symm
              simp only [fstep, hl] at ⊢
              rw [applyPrim_pPred_callable heap b v]
              obtain ⟨hhk, hwf⟩ := heapOk_framesWf_push_nolocs
                (i := .kTestVar x (.pPred "IsCallable" b)) (v := .boolean (b == hasCallV heap v))
                (by simp [locsOf]) hpre.2.1 hpre.2.2.1
              refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kTestVar_pPred_callable_present
                  (hsc := hsc) hpre.1 hΓ hpre.2.2.2.1.1, hpre.2.2.2.1.2⟩, ?_⟩
              rw [machineRet_head_swap]
              exact hpre.2.2.2.2

theorem SR_kEval_fused_step (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (e : Expr) (x : «String») (p : Prim) (s : FM) (r : Ty)
    (hstep : ∀ (stmts : List Instr) (env : Env) (eval : List JSValue)
        (ret : «String») (fs : List Fr) (heap : Heap) (nl : Nat),
      fstep reg (FM.frames
          (⟨.kEval e :: stmts, env, eval, ret⟩ :: fs) heap nl)
        = FM.frames (⟨.kTestVar x p :: stmts, env, eval, ret⟩ :: fs) heap nl)
    (hchk : ∀ (rd : Ty) (rest : List Instr) (Γ : TyEnv) (σ : List Ty),
      checkSeq sigs rd { η := η, Γ := Γ, σ := σ } (.kEval e :: rest)
        = checkSeq sigs rd { η := η, Γ := Γ, σ := σ } (.kTestVar x p :: rest)) :
    SR_arm sigs reg η (.kEval e) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead] at hpre ⊢
          rw [hstep stmts env eval ret fs' heap nl]
          simp only [stateTyped, framesTypedFrom] at hpre ⊢
          obtain ⟨hhk, hwf⟩ := heapOk_framesWf_stmts_swap
            (j := .kTestVar x p) hpre.2.1 hpre.2.2.1
            ⟨instrWf_kTestVar, hpre.2.2.1.1.2⟩
          refine ⟨η, hpre.1, hhk, hwf, ⟨frameTyped_kEval_fused (hchk _ _ _ _) hpre.2.2.2.1.1,
            hpre.2.2.2.1.2⟩, ?_⟩
          rw [machineRet_head_swap]
          exact hpre.2.2.2.2

theorem SR_kEval_isNull_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isNull (.nv x))) s r :=
  SR_kEval_fused_step sigs reg η (.isNull (.nv x)) x .pIsNull s r
    (by intro _ _ _ _ _ _ _; rfl)
    (by intro _ _ _ _; simp [checkSeq])

theorem SR_kEval_isNormalC_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isNormalC (.nv x))) s r :=
  SR_kEval_fused_step sigs reg η (.isNormalC (.nv x)) x .pIsNormalC s r
    (by intro _ _ _ _ _ _ _; rfl)
    (by intro _ _ _ _; simp [checkSeq])

theorem SR_kEval_isThrowC_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isThrowC (.nv x))) s r :=
  SR_kEval_fused_step sigs reg η (.isThrowC (.nv x)) x .pIsThrowC s r
    (by intro _ _ _ _ _ _ _; rfl)
    (by intro _ _ _ _; simp [checkSeq])

theorem SR_kEval_isCompletion_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isCompletion (.nv x))) s r :=
  SR_kEval_fused_step sigs reg η (.isCompletion (.nv x)) x .pIsCompletion s r
    (by intro _ _ _ _ _ _ _; rfl)
    (by intro _ _ _ _; simp [checkSeq])

theorem SR_kEval_isType_nv (sigs : SigTable) (reg : AOReg) (η : HeapCallableTy)
    (ty : «String») (x : «String») (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kEval (.isType ty (.nv x))) s r :=
  SR_kEval_fused_step sigs reg η (.isType ty (.nv x)) x (.pIsType ty) s r
    (by intro _ _ _ _ _ _ _; rfl)
    (by intro _ _ _ _; simp [checkSeq])

theorem popAObj_normalizeObj (η : HeapCallableTy) (loc : Nat) (σ : List Ty) :
    popAObj ([normalizeAtom η (typeOfV (JSValue.obj loc))] :: σ) = some σ := by
  cases hη : η loc <;>
    simp [popAObj, popA, popTy, tmoves, tmovesV, typeOfV, normalizeAtom, hη]

theorem getProto_obj_slot (η : HeapCallableTy) (p : Nat) :
    slotLe [normalizeAtom η (typeOfV (.compl Bool.false (JSValue.obj p)))]
      (complTy (mopResult "GetPrototypeOf")) := by
  cases hη : η p <;>
    simp [slotLe, tyLe, tmoves, tmovesV, typeOfV, normalizeAtom,
      complTy, complPayload, mopResult, objT, anyTags, langTags, anyOf, hη]

theorem getProto_obj_cov (η : HeapCallableTy) (p : Nat) :
    tyCov η [normalizeAtom η (typeOfV (.compl Bool.false (JSValue.obj p)))]
      (complTy (mopResult "GetPrototypeOf")) := by
  cases hη : η p <;>
    simp [tyCov, atomCov, tmovesV, typeOfV, normalizeAtom,
      complTy, complPayload, mopResult, objT, anyTags, langTags, anyOf,
      decAgree, predDecide, hη]

theorem getProto_null_slot (η : HeapCallableTy) :
    slotLe [normalizeAtom η (typeOfV (.compl Bool.false JSValue.null))]
      (complTy (mopResult "GetPrototypeOf")) := by
  refine ⟨?_, by simp⟩
  apply tyLe_of_atom_cov
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine ⟨VTy.complN (VTy.anyValue Ctor.null), ?_, by
    simp [normalizeAtom, typeOfV, tmovesV, tagOf]⟩
  simp only [complTy, complPayload, mopResult]
  exact List.mem_cons_self

theorem getProto_null_cov (η : HeapCallableTy) :
    tyCov η [normalizeAtom η (typeOfV (.compl Bool.false JSValue.null))]
      (complTy (mopResult "GetPrototypeOf")) := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine ⟨VTy.complN (VTy.anyValue Ctor.null), ?_, atomCov_complN_of
    (atomCov_of_pure_cover η (by rfl) (by trivial))⟩
  simp only [complTy, complPayload, mopResult]
  exact List.mem_cons_self

theorem frameTyped_kIMeth_getProto_obj {sigs : SigTable} {r : Ty}
    {loc p : Nat} {rest : List Instr} {env : Env}
    {older : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (h : frameTyped sigs η r
      ⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, JSValue.obj loc :: older, ret⟩) :
    frameTyped sigs η r
      ⟨rest, env, .compl Bool.false (JSValue.obj p) :: older, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hpop : popAObj
      ([normalizeAtom η (typeOfV (JSValue.obj loc))] ::
        older.map (fun x => [normalizeAtom η (typeOfV x)]))
      = some (older.map (fun x => [normalizeAtom η (typeOfV x)])) :=
    popAObj_normalizeObj η loc _
  have hchk : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.obj loc))] ::
          older.map (fun x => [normalizeAtom η (typeOfV x)]) }
      (.kIMeth "GetPrototypeOf" 0 :: rest)
      = checkSeq sigs r
          { η := η, Γ := envTyOf η env, σ := complTy (mopResult "GetPrototypeOf") ::
              older.map (fun x => [normalizeAtom η (typeOfV x)]) } rest := by
    simp [checkSeq, step1, mopArity, popTyN, hpop, forkTC_cons]
  rw [hchk] at h
  exact frameTyped_pushRefine (ret := ret) hsc
    (T := complTy (mopResult "GetPrototypeOf"))
    (getProto_obj_slot η p) (getProto_obj_cov η p) h

theorem frameTyped_kIMeth_getProto_null {sigs : SigTable} {r : Ty}
    {loc : Nat} {rest : List Instr} {env : Env}
    {older : List JSValue} {ret : «String»} {hsc : sigParamsClosed sigs}
    (h : frameTyped sigs η r
      ⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, JSValue.obj loc :: older, ret⟩) :
    frameTyped sigs η r
      ⟨rest, env, .compl Bool.false JSValue.null :: older, ret⟩ := by
  simp only [frameTyped, frameWorld, List.map_cons] at h ⊢
  have hpop : popAObj
      ([normalizeAtom η (typeOfV (JSValue.obj loc))] ::
        older.map (fun x => [normalizeAtom η (typeOfV x)]))
      = some (older.map (fun x => [normalizeAtom η (typeOfV x)])) :=
    popAObj_normalizeObj η loc _
  have hchk : checkSeq sigs r
      { η := η, Γ := envTyOf η env, σ := [normalizeAtom η (typeOfV (JSValue.obj loc))] ::
          older.map (fun x => [normalizeAtom η (typeOfV x)]) }
      (.kIMeth "GetPrototypeOf" 0 :: rest)
      = checkSeq sigs r
          { η := η, Γ := envTyOf η env, σ := complTy (mopResult "GetPrototypeOf") ::
              older.map (fun x => [normalizeAtom η (typeOfV x)]) } rest := by
    simp [checkSeq, step1, mopArity, popTyN, hpop, forkTC_cons]
  rw [hchk] at h
  exact frameTyped_pushRefine (ret := ret) hsc
    (T := complTy (mopResult "GetPrototypeOf"))
    (getProto_null_slot η) (getProto_null_cov η) h

theorem frameTyped_kIMeth_getProto_reject {sigs : SigTable} {r : Ty}
    {v : JSValue} {rest : List Instr} {env : Env}
    {older : List JSValue} {ret : «String»}
    (hv : ¬ ∃ loc, v = JSValue.obj loc) :
    frameTyped sigs η r
      ⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, v :: older, ret⟩ = False := by
  cases v with
  | obj loc => exact absurd ⟨loc, rfl⟩ hv
  | undefined | null | boolean _ | number _ | str _ | listV _ | descV _ =>
      simp [frameTyped, frameWorld, checkSeq, step1, mopArity, popTyN,
        popAObj, popA, popTy, tmoves, tmovesV, typeOfV, normalizeAtom,
        tagOf, List.map_cons]
  | compl abrupt w =>
      have hnc : ∀ b, tmoves [normalizeAtom η (typeOfV (JSValue.compl abrupt w))]
          [VTy.anyValue (Ctor.obj b)] = Bool.false := by
        intro b
        cases abrupt with
        | false =>
            rw [typeOfV.eq_2, normalizeAtom.eq_2]
            simp [tmoves, tmovesV]
        | true =>
            rw [typeOfV.eq_3]
            change tmovesV VTy.complT (VTy.anyValue (Ctor.obj b)) = Bool.false
            rfl
      have hn : popAObj
          ([normalizeAtom η (typeOfV (JSValue.compl abrupt w))] ::
            older.map (fun x => [normalizeAtom η (typeOfV x)])) = none := by
        simp [popAObj, popA, popTy, hnc Bool.true, hnc Bool.false]
      simp [frameTyped, frameWorld, checkSeq, step1, mopArity, popTyN,
        hn, List.map_cons]

theorem frameTyped_kIMeth_getProto_nil {sigs : SigTable} {r : Ty}
    {rest : List Instr} {env : Env} {ret : «String»} :
    frameTyped sigs η r
      ⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, [], ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1, mopArity, popTyN, popAObj, popA, popTy]

theorem heapOk_object_proto {heap : Heap} {nl : Nat} :
    ∀ (fs : List Fr), heapOk heap nl fs ->
      ∀ l < nl, ∀ o, heap l = some o ->
        ∀ p, o.proto = some p -> p < nl ∧ (heap p).isSome = Bool.true := by
  intro fs
  induction fs with
  | nil =>
      intro h l hl o ho p hp
      exact (h.1 l hl o ho).1.2 p hp
  | cons f fs ih =>
      intro h l hl o ho p hp
      exact ih h.2 l hl o ho p hp

theorem fstep_getproto_none {reg : AOReg} {heap : Heap} {nl loc : Nat}
    {rest : List Instr} {env : Env} {older : List JSValue} {ret : «String»}
    {fs : List Fr} {o : JsObj}
    (hheap : heap loc = some o) (hproto : o.proto = none) :
    fstep reg (FM.frames
        (⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, JSValue.obj loc :: older, ret⟩ :: fs)
        heap nl)
    = FM.frames (⟨rest, env, JSValue.compl Bool.false JSValue.null :: older, ret⟩ :: fs)
        heap nl := by
  simp [fstep, hheap, hproto]

theorem fstep_getproto_some {reg : AOReg} {heap : Heap} {nl loc p : Nat}
    {rest : List Instr} {env : Env} {older : List JSValue} {ret : «String»}
    {fs : List Fr} {o : JsObj}
    (hheap : heap loc = some o) (hproto : o.proto = some p) :
    fstep reg (FM.frames
        (⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, JSValue.obj loc :: older, ret⟩ :: fs)
        heap nl)
    = FM.frames
        (⟨rest, env, JSValue.compl Bool.false (JSValue.obj p) :: older, ret⟩ :: fs)
        heap nl := by
  simp [fstep, hheap, hproto]

theorem stateTyped_getProto_push {sigs : SigTable} {η : HeapCallableTy}
    {r : Ty} {heap : Heap} {nl : Nat}
    {rest : List Instr} {env : Env} {older : List JSValue}
    {ret : «String»} {fs : List Fr} {loc : Nat} {v : JSValue}
    (hv : ∀ l ∈ locsOf v, l < nl ∧ (heap l).isSome = Bool.true)
    (hpre : stateTyped sigs η r (FM.frames
      (⟨.kIMeth "GetPrototypeOf" 0 :: rest, env, JSValue.obj loc :: older, ret⟩ :: fs)
      heap nl))
    (hft : frameTyped sigs η (sigRetTy sigs ret)
      ⟨rest, env, v :: older, ret⟩) :
    stateTyped sigs η r (FM.frames
      (⟨rest, env, v :: older, ret⟩ :: fs) heap nl) := by
  simp only [stateTyped, framesTypedFrom] at hpre ⊢
  refine ⟨hpre.1, heapOk_cons_intro
      (f := ⟨rest, env, v :: older, ret⟩) (by
        intro l hl
        rcases mem_frameLocs_cons_eval hl with hl | hl
        · exact hv l hl
        · refine hpre.2.1.1 l ?_
          show l ∈ List.flatMap locsOf (JSValue.obj loc :: older)
            ++ List.flatMap locsOf (List.map Prod.snd env)
          rcases List.mem_append.mp hl with hl | hl
          · exact List.mem_append_left _
              (List.mem_append_right _ hl)
          · exact List.mem_append_right _ hl) hpre.2.1.2,
    ⟨instrsWf_tail hpre.2.2.1.1, hpre.2.2.1.2⟩,
    ⟨hft, hpre.2.2.2.1.2⟩, ?_⟩
  rw [machineRet_head_swap]
  exact hpre.2.2.2.2

theorem SR_kIMeth_getPrototypeOf (sigs : SigTable) (reg : AOReg)
    (η : HeapCallableTy) (s : FM) (r : Ty) :
    SR_arm sigs reg η (.kIMeth "GetPrototypeOf" 0) s r := by
  intro _ _ hsc hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead] at hpre
          have hs := hpre
          simp only [withHead, stateTyped, framesTypedFrom] at hs
          cases eval with
          | nil =>
              exfalso
              have h1 : frameTyped sigs η (sigRetTy sigs ret)
                  ⟨.kIMeth "GetPrototypeOf" 0 :: stmts, env, [], ret⟩ :=
                hs.2.2.2.1.1
              rw [frameTyped_kIMeth_getProto_nil] at h1
              exact h1.elim
          | cons v older =>
              cases v with
              | undefined | null | boolean _ | number _ | str _ | listV _
                  | compl _ _ | descV _ =>
                  exfalso
                  have h1 := hs.2.2.2.1.1
                  rw [← frameTyped_eq_frameChecks] at h1
                  rw [frameTyped_kIMeth_getProto_reject (by
                    intro hobj
                    obtain ⟨loc, hloc⟩ := hobj
                    nomatch hloc)] at h1
                  exact h1.elim
              | obj loc =>
                  have hlocmem : loc ∈ frameLocs
                      ⟨.kIMeth "GetPrototypeOf" 0 :: stmts, env,
                        JSValue.obj loc :: older, ret⟩ := by
                    simp [frameLocs, locsOf]
                  obtain ⟨hloclt, hheap⟩ := hs.2.1.1 loc hlocmem
                  cases hheapo : heap loc with
                  | none =>
                      exact absurd hheap (by rw [hheapo] at hheap; simp at hheap)
                  | some o =>
                      cases hproto : o.proto with
                      | none =>
                          simp only [withHead] at ⊢
                          rw [fstep_getproto_none hheapo hproto]
                          exact ⟨η, stateTyped_getProto_push
                            (v := JSValue.compl Bool.false JSValue.null)
                            (by simp [locsOf]) hpre
                            (frameTyped_kIMeth_getProto_null
                              (hsc := hsc) hs.2.2.2.1.1)⟩
                      | some p =>
                          have hprotolive :=
                            heapOk_object_proto fs' hs.2.1.2 loc hloclt o hheapo p hproto
                          have hvloc : ∀ l ∈ locsOf
                              (JSValue.compl Bool.false (JSValue.obj p)),
                              l < nl ∧ (heap l).isSome = Bool.true := by
                            intro l hl
                            have lp : l = p := by simpa [locsOf] using hl
                            subst lp
                            exact hprotolive
                          simp only [withHead] at ⊢
                          rw [fstep_getproto_some hheapo hproto]
                          exact ⟨η, stateTyped_getProto_push hvloc hpre
                            (frameTyped_kIMeth_getProto_obj
                              (hsc := hsc) hs.2.2.2.1.1)⟩
theorem frameTyped_kIMeth_badArity {sigs : SigTable} {r : Ty}
    {nm : «String»} {n : Nat} {rest : List Instr}
    {env : Env} {eval : List JSValue} {ret : «String»}
    (har : (mopArity nm == some n) = Bool.false) :
    frameTyped sigs η r
      ⟨.kIMeth nm n :: rest, env, eval, ret⟩ = False := by
  simp [frameTyped, frameWorld, checkSeq, step1, har]

theorem SR_kIMeth_badArity (sigs : SigTable) (reg : AOReg)
    (η : HeapCallableTy) (nm : «String») (n : Nat) (s : FM) (r : Ty)
    (har : (mopArity nm == some n) = Bool.false) :
    SR_arm sigs reg η (.kIMeth nm n) s r := by
  intro _ _ _ hpre
  cases s with
  | fdone => exact ⟨η, hpre⟩
  | fell => exact ⟨η, hpre⟩
  | frames fs heap nl =>
      cases fs with
      | nil => exact ⟨η, hpre⟩
      | cons f fs' =>
          obtain ⟨stmts, env, eval, ret⟩ := f
          simp only [withHead, stateTyped, framesTypedFrom] at hpre
          exfalso
          have h1 : frameTyped sigs η (sigRetTy sigs ret)
              ⟨.kIMeth nm n :: stmts, env, eval, ret⟩ :=
            hpre.2.2.2.1.1
          rw [frameTyped_kIMeth_badArity har] at h1
          exact h1.elim

/- ## Proof layer XXIII: the falls' eta preservation.

    Every world the checker produces shares the input world's eta —
    the checker NEVER touches eta (all world updates are Gamma/sigma
    only; step1's worlds come out of step1_eta itself). This is the
    body-level fact the loop-iteration covariance needs (the falls'
    envCov cast to the join's eta — LoopFuel's BodyEtaPreserved). -/