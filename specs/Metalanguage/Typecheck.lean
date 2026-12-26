import Metalanguage.Grammar

/-- Append only grows the structural size. -/
theorem sizeOf_append_le {α : Type} [SizeOf α] :
    ∀ (t rest : List α), sizeOf (t ++ rest) ≤ sizeOf t + sizeOf rest := by
  intro t rest
  induction t with
  | nil => simp [List.nil_append]
  | cons a t ih =>
      show 1 + sizeOf a + sizeOf (t ++ rest) ≤ 1 + sizeOf a + sizeOf t + sizeOf rest
      omega

/- # Static typechecking: the flat lattice + pending completions.

    Types are SETS over a closed constructor universe, always in FLAT
    form: Ty = List VTy, a disjunction of atoms with no nesting. A
    test `x is a T` SPLITS the world (then: x ∩ T, verdict singleton
    true; else: x − T, verdict singleton false). Completions are NOT
    types: a world parks at most one completion (pending), pushed by
    bare kCall/kIMeth and completion literals, peeked by kTest,
    extracted by kUnwrap, re-parked by pWrapC/pThrowC, exempt at
    kRet. Descriptor well-formedness is part of the tag's meaning:
    anyValue desc = any well-formed descriptor; desc fs = exactly
    these fields. -/

/- ## Constructor tags (the coarse universe) -/

inductive Ctor where
  | undef | null | bool | num | str | obj (callable : Bool) | list | desc
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

def objTags : List Ctor := [.obj Bool.true, .obj Bool.false]
def Ctor.isObj : Ctor → Bool
  | .obj _ => Bool.true
  | _ => Bool.false
def langTags : List Ctor := [.undef, .null, .bool, .num, .str] ++ objTags
def anyTags : List Ctor := langTags ++ [.list, .desc]

/- ## Descriptor fields -/

inductive Field where
  | value | writable | getter | setter | enumerable | configurable
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

def fData : List Field := [.value, .writable]
def fAcc : List Field := [.getter, .setter]

/-- Well-formed field-set: never both a data field and an accessor
    field — the spec's descriptor-disjointness invariant. -/
def wfFields (fs : List Field) : Bool :=
  !(fs.any (fun fld => fData.contains fld) && fs.any (fun fld => fAcc.contains fld))

def fieldsOf : Descriptor → List Field
  | .mk value writ get set enum conf =>
      (if value.isSome then [Field.value] else [])
      ++ (if writ.isSome then [Field.writable] else [])
      ++ (if get.isSome then [Field.getter] else [])
      ++ (if set.isSome then [Field.setter] else [])
      ++ (if enum.isSome then [Field.enumerable] else [])
      ++ (if conf.isSome then [Field.configurable] else [])

/- ## Atoms: the flat value layer -/

/- THE FLAT UNIVERSE: ONE eval stack, ONE lattice. A completion is
    an ordinary value whose atom says so — no pending field, no
    splitStack: the slot's type gives its position and kind. The
    four constructors below are the BARE forms (plain values); the
    two above them are the COMPLETION forms. `isBareVTy` is the
    two-arm classification. -/
inductive VTy where
  | complN (p : VTy)             -- normal completion, payload of type p
  | complT                       -- throw completion
  | anyValue (c : Ctor)          -- any bare value of this class
  | isValue (v : JSValue)        -- exactly this bare value (singleton)
  | desc (fs : List Field)      -- bare descriptor with exactly this field-set
  | notPresent                   -- the bare binding is absent (optional arg)
  deriving Repr, BEq, ReflBEq, LawfulBEq

/-- The classification: bare value vs completion. -/
def isBareVTy : VTy → Bool
  | .complN _ | .complT => Bool.false
  | _ => Bool.true

/-- A flat type: a finite disjunction of atoms. -/
abbrev Ty := List VTy

/-- A parked completion: normal payload (a flat type) or a throw. -/
inductive Pending where
  | normal (t : Ty)
  | throw
  deriving Repr

def tagOf : JSValue → Ctor
  | .undefined => .undef | .null => .null
  | .boolean _ => .bool | .number _ => .num | .str _ => .str
  | .obj _ => .obj Bool.false | .listV _ => .list | .descV _ => .desc
  | .compl _ _ => .undef        -- completions are never stack atoms

/-- Canonical abstraction of a stack value — completions included:
    they are ordinary values, abstracted where they sit. -/
def typeOfV : JSValue → VTy
  | .descV d => .desc (fieldsOf d)
  | .compl Bool.false v => .complN (typeOfV v)
  | .compl Bool.true _ => .complT
  | v => .isValue v

def anyOf (cs : List Ctor) : Ty := cs.map VTy.anyValue
def langT : Ty := anyOf langTags
def objT : Ty := [.anyValue (.obj Bool.true), .anyValue (.obj Bool.false)]
def anyT : Ty := anyOf anyTags

/-- Heap-level callability facts. At an object location, `true`
    denotes a builtin/callable object and `false` an ordinary or other
    non-callable object. -/
abbrev HeapCallableTy := Nat → Bool
instance : Repr HeapCallableTy := ⟨fun _ _ => "<heap-callability>"⟩

/-- Resolve exact object singletons through heap callability, including
    object payloads parked inside normal completions. -/
def normalizeAtom (η : HeapCallableTy) : VTy → VTy
  | .isValue (.obj loc) => .anyValue (.obj (η loc))
  | .complN p => .complN ((normalizeAtom η) p)
  | a => a

def normalizeTy (η : HeapCallableTy) : Ty → Ty :=
  fun t => t.map (normalizeAtom η)

def eraseDups {α : Type} [BEq α] [LawfulBEq α] : List α → List α
  | [] => []
  | a :: as =>
      let rest := eraseDups as
      if rest.contains a then rest else a :: rest

theorem mem_eraseDups {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ as : List α, a ∈ eraseDups as ↔ a ∈ as := by
  intro as
  induction as with
  | nil => simp [eraseDups]
  | cons b bs ih =>
      simp only [eraseDups]
      split
      · next hcontains =>
          constructor
          · intro h
            rw [ih] at h
            exact List.mem_cons.mpr (Or.inr h)
          · intro h
            rcases List.mem_cons.mp h with rfl | h
            · exact List.contains_iff_mem.mp hcontains
            · exact (ih).mpr h
      · next hcontains =>
          constructor
          · intro h
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons.mpr (Or.inl rfl)
            · exact List.mem_cons.mpr (Or.inr ((ih).mp h))
          · intro h
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons.mpr (Or.inl rfl)
            · exact List.mem_cons.mpr (Or.inr ((ih).mpr h))

def generalizeAtom (η : HeapCallableTy) : VTy → VTy
  | .isValue (.obj loc) => .anyValue (.obj (η loc))
  | .isValue v => .anyValue (tagOf v)
  | .desc _ => .anyValue .desc
  | .complN p => .complN (generalizeAtom η p)
  | a => a

def generalizeTy (η : HeapCallableTy) : Ty → Ty :=
  fun t => eraseDups (t.map (generalizeAtom η))

/- ## Subtyping: a finite grid on atoms; forall-exists on flat types -/

def tmovesV : VTy → VTy → Bool
  | .complN p, .complN q => tmovesV p q
  | .complT, .complT => Bool.true
  | .anyValue c, .anyValue c' => decide (c = c')
  | .isValue v, .isValue w => v == w
  | .isValue v, .anyValue c => decide (tagOf v = c)
  | .desc fs, .desc fs' => decide (fs = fs')
  | .desc _, .anyValue .desc => Bool.true
  | .notPresent, .notPresent => Bool.true
  | _, _ => Bool.false

def tmoves (t u : Ty) : Bool :=
  t.all (fun a => u.any (fun b => tmovesV a b))

def leTy : List Ty → List Ty → Bool
  | [], [] => Bool.true
  | t :: ts, t' :: ts' => tmoves t t' && leTy ts ts'
  | _, _ => Bool.false

/- ## Meets and differences on the flat lattice -/

/-- Atom meet; none = empty. -/
def meetAtom : VTy → VTy → Option VTy
  | .anyValue c, .anyValue c' => if c = c' then some (.anyValue c) else none
  | .isValue v, .isValue w => if v == w then some (.isValue v) else none
  | .desc fs, .desc fs' => if fs = fs' then some (.desc fs) else none
  | .desc fs, .anyValue .desc => some (.desc fs)
  | .anyValue .desc, .desc fs => some (.desc fs)
  | .isValue v, .anyValue c => if tagOf v = c then some (.isValue v) else none
  | .anyValue c, .isValue v => if tagOf v = c then some (.isValue v) else none
  | .notPresent, .notPresent => some .notPresent
  | _, _ => none

def meetTy (S T : Ty) : Ty :=
  S.flatMap (fun a => T.flatMap (fun b =>
    match meetAtom a b with
    | some m => [m]
    | none => []))

/-- Atom difference: filtration by ¬(a ⊑ T) - EXCEPT the boolean
    class, which PUNCTURES: any-bool − is-true = is-false (and vice
    versa). Booleans are the one class whose singleton-complement is
    a finite union of atoms (both inhabitants are singleton atoms),
    so `If x is true ... If x is false ...` chains (ToString 5-6)
    exhaust the class instead of leaking any-bool into later
    asserts. The tests are match-predicates (case-bash-invertible;
    no BEq in proofs). -/
def isBoolSing (b : Bool) (c : VTy) : Bool :=
  match c with | .isValue (.boolean b') => b == b' | _ => Bool.false

def isBoolClass (c : VTy) : Bool :=
  match c with | .anyValue .bool => Bool.true | _ => Bool.false

def removeAtom (a : VTy) (T : Ty) : Ty :=
  if T.any (fun b => tmovesV a b) then []
  else if isBoolClass a then
    if T.any (isBoolSing Bool.true) && T.any (isBoolSing Bool.false) then []
    else if T.any (isBoolSing Bool.true) then [.isValue (.boolean Bool.false)]
    else if T.any (isBoolSing Bool.false) then [.isValue (.boolean Bool.true)]
    else [.anyValue .bool]
  else [a]

/-- Difference: per-atom removal (see removeAtom). -/
def removeTy (S T : Ty) : Ty :=
  S.flatMap (fun a => removeAtom a T)

/- ## Signature tables

    A signature's return is a COMPLETION JUDGEMENT: the list of
    deliveries the function may produce - e.g. [normal t1, throw] or
    just [normal t1] (total). Parking splits over exactly these
    alternatives (one world each); a throw world exists only if the
    judgement says so. Judgement soundness is enforced per body:
    a certified body whose judgement omits throw must never exit
    via a throw (Flows.throws). -/

abbrev SigTable := List («String» × (List Ty × List Pending))

def complCanThrow (cs : List Pending) : Bool :=
  cs.any (fun c => match c with | .throw => Bool.true | _ => Bool.false)

/-- The payload union of a completion judgement (bare). -/
def complPayload (cs : List Pending) : Ty :=
  (cs.filterMap (fun c => match c with
    | .normal t => some t | .throw => none)).flatten

/-- A completion judgement as ONE stack-slot type: the normal
    payload alternatives as complN atoms, plus complT iff declared.
    This is what a call pushes and what a frame returns. -/
def complTy (cs : List Pending) : Ty :=
  (cs.filterMap (fun c => match c with
    | .normal t => some (t.map VTy.complN) | .throw => none)).flatten
  ++ (if complCanThrow cs then [VTy.complT] else [])

def sigFind : SigTable → «String» → Option (List Ty × List Pending)
  | [], _ => none
  | (n, s) :: rest, f => if n == f then some s else sigFind rest f

def sigParams (sigs : SigTable) (name : «String») : List Ty :=
  match sigFind sigs name with
  | some (ps, _) => ps
  | none => []

/-- The callee's completion judgement (unknown callee: worst case). -/
def sigCompls (sigs : SigTable) (name : «String») : List Pending :=
  match sigFind sigs name with
  | some (_, cs) => cs
  | none => [.throw]

def sigRetTy (sigs : SigTable) (name : «String») : Ty :=
  complTy (sigCompls sigs name)

abbrev TyEnv := List («String» × Ty)

def zipTy : List «String» → List Ty → TyEnv
  | [], [] => []
  | x :: xs, t :: ts => (x, t) :: zipTy xs ts
  | _, _ => []

def tyLookup : TyEnv → «String» → Option Ty
  | [], _ => none
  | (n, t) :: r, x => if n == x then some t else tyLookup r x

def mopArity : «String» → Option Nat
  | "Get" => some 2
  | "GetOwnProperty" => some 1
  | "GetPrototypeOf" => some 0
  | "Call" => some 2
  | _ => none

def mopResult : «String» → List Pending
  -- [[Get]] (OrdinaryGet) and [[Call]] (builtin/registry code) can
  -- throw: their result unions carry the throw alternative.
  | "Get" | "Call" => [.normal langT, .throw]
  -- Iterator Record fields: [[Iterator]] is an Object (spec 7.4.1);
  -- the others are dynamic guards.
  | "Iterator" => [.normal objT]
  | "NextMethod" | "Done" => [.normal langT]
  | "GetPrototypeOf" => [.normal ([.anyValue .null] ++ objT)]
  | "Value" | "Getter" | "Setter" => [.normal langT]
  | "Writable" | "Enumerable" | "Configurable" => [.normal [.anyValue .bool]]
  | "GetOwnProperty" =>
      -- stored descriptors are completed at write time: data-complete
      -- or accessor-complete (the spec's disjointness invariant)
      [.normal [.desc [.value, .writable, .enumerable, .configurable]],
       .normal [.desc [.getter, .setter, .enumerable, .configurable]],
       .normal [.anyValue .undef]]
  | _ => [.normal anyT, .throw]

def mopPayload («nm» : «String») : Ty := complPayload (mopResult nm)

/- ## Worlds -/

structure World where
  η : HeapCallableTy := fun _ => Bool.false
  Γ : TyEnv
  σ : List Ty
  deriving Repr

abbrev Worlds := List World

def genericJoinTy (η : HeapCallableTy) (t u : Ty) : Ty :=
  eraseDups (generalizeTy η t ++ generalizeTy η u)

def lookupTyOrAbsent (Γ : TyEnv) (x : «String») : Ty :=
  (tyLookup Γ x).getD [.notPresent]

/-- Generic loop invariant binding: every body-written variable is
    widened to the finite top of bare values. This deliberately trades
    precision for monotonicity under world refinement. -/
def genericJoinBinding (η : HeapCallableTy) (Γ : TyEnv)
    (ws : Worlds) (xs : List «String») (x : «String») : Ty :=
  anyT

def genericJoinEnv (η : HeapCallableTy) (Γ : TyEnv)
    (ws : Worlds) (xs : List «String») : TyEnv :=
  (xs.map fun x => (x, genericJoinBinding η Γ ws xs x)) ++ Γ

def envGenericStable (η : HeapCallableTy) (Γ : TyEnv)
    (ws : Worlds) (xs : List «String») : Bool :=
  xs.all fun x =>
    (genericJoinBinding η Γ ws xs x ==
      lookupTyOrAbsent Γ x)

def worldsStacksEmpty (ws : Worlds) : Bool :=
  ws.all fun w => w.σ.length == 0

/- ## Expression typing (no side conditions; the is-family refines
    only via the kEval split below) -/

mutual
def typesOf (sigs : SigTable) (Γ : TyEnv) : List Expr → Option (List Ty)
  | [] => some []
  | x :: xs =>
      match typeOfE sigs Γ x, typesOf sigs Γ xs with
      | some t, some ts => some (t :: ts)
      | _, _ => none
termination_by es => sizeOf es

/-- The payloads of the complN atoms, as one flat type. -/
def payloadsOf (t : Ty) : Ty :=
  t.flatMap (fun a => match a with | .complN p => [p] | _ => [])

/-- The completion-kind decider for the splitP1 stratum. -/
def primDecide : Prim → Option (VTy → Bool)
  | .pIsNormalC =>
      some (fun t => match t with
        | .complN _ => Bool.true
        | _ => Bool.false)
  | .pIsThrowC =>
      some (fun t => match t with
        | .complT => Bool.true
        | _ => Bool.false)
  | .pIsCompletion =>
      some (fun t => match t with
        | .complN _ | .complT => Bool.true
        | _ => Bool.false)
  | _ => none

/-- complN-only slot -> payload atoms (none if mixed/bare). -/
def payloadOf : Ty → Option Ty
  | [] => none
  | [.complN p] => some [p]
  | .complN p :: rest =>
      match payloadOf rest with
      | some ps => some (p :: ps)
      | none => none
  | _ => none

/-- bare-only slot -> atoms (none if any completion atom). -/
def bareOf : Ty → Option Ty
  | [] => some []
  | a :: rest =>
      match isBareVTy a with
      | Bool.true => (bareOf rest).map (fun ps => a :: ps)
      | Bool.false => none

def typeOfE (sigs : SigTable) (Γ : TyEnv) : Expr → Option Ty
  | .nv x => tyLookup Γ x
  | .nat n => some [.isValue (.number ↑n)]
  | .const (.listV vs) =>
      -- a list CONSTANT may not carry completion elements: nothing
      -- in the lattice abstracts them, and the for-each element world
      -- (anyT) would be unsound for them (same policy as listE/kMkList)
      if vs.all (fun v => tmoves [typeOfV v] anyT) then
        some [typeOfV (.listV vs)] else none
  | .const v => some [typeOfV v]
  | .varNotPresent _ => some [.anyValue .bool]
  | .isNormalC _ | .isThrowC _ | .isCompletion _ => some [.anyValue .bool]
  | .complValue e =>
      match typeOfE sigs Γ e with
      | some t => payloadOf t
      | none => none
  | .completionOf e =>
      match typeOfE sigs Γ e with
      | some t => bareOf t |>.map (fun bt => bt.map VTy.complN)
      | none => none
  | .call f as =>
      match sigFind sigs f with
      | some (ps, retj) =>
          match typesOf sigs Γ as with
          | some ts =>
              if leTy ts ps
                 || (as.length == ps.length - 1
                     && leTy ts (ps.dropLast))
              then some (complPayload retj) else none
          | none => none
      | none => none
  | .imeth nm recv args =>
      match mopArity nm with
      | some k =>
          if args.length == k
             && (match typeOfE sigs Γ recv with
                 | some t => tmoves t objT
                 | none => Bool.false)
             && (typesOf sigs Γ args).isSome
          then some (mopPayload nm) else none
      | none => none
  | .ifield nm x =>
      -- `.[[Value]]` is POLYMORPHIC by receiver: on a normal
      -- completion it is the payload read (IteratorClose's
      -- innerResult.[[Value]]); otherwise the zero-arg-MOP
      -- deviation / dynamic guard as before.
      if nm == "Value" then
        match typeOfE sigs Γ x with
        | some t =>
            match payloadOf t with
            | some ps => some ps
            -- a mixed slot: the read, when normal, is SOME declared
            -- payload (union of the complN atoms' payloads); the
            -- bare part reads as the field MOP. A refined
            -- pure-complN slot then refines this union.
            | none =>
                some (payloadsOf t ++ mopPayload nm)
        | none => none
      else
        if (typeOfE sigs Γ x).isSome then some (mopPayload nm) else none
  | .listE es =>
      -- list elements must be completion-free: the list's slot
      -- type forgets them, so a completion element could never be
      -- abstracted by the element world of a for-each (kMkList's
      -- popTyN anyT enforces the same on the expansion path)
      if (typesOf sigs Γ es).isSome &&
          ((typesOf sigs Γ es).getD []).all (fun t => tmoves t anyT) then
        some [.anyValue .list] else none
  | .isObject x =>
      -- refinement: an obj-only receiver makes the test decidable
      -- (IteratorClose's step-1 assert discharges)
      match typeOfE sigs Γ x with
      | some t =>
          if tmoves t objT then some [.isValue (.boolean Bool.true)]
          else if (removeTy t objT).isEmpty && !t.isEmpty then
            some [.isValue (.boolean Bool.false)]
          else some [.anyValue .bool]
      | none => none
  | .isNotObject x | .isNotUndefined x | .hasCall x
  | .hasCtor x | .isU x | .isBoolVal _ x | .isStrVal _ x
  | .isNullOrUnd x | .isNull x | .isType _ x | .hasField _ x =>
      if (typeOfE sigs Γ x).isSome then some [.anyValue .bool] else none
termination_by e => sizeOf e
end

/- ## Flows and results -/

structure Flows where
  exits : Bool
  /- Some path exited via kRet with a THROWN pending: the checked
     body can produce an abrupt answer. Judgement soundness: if the
     signature's completion judgement omits throw, this must be
     false (typecheckAO enforces it). -/
  throws : Bool
  falls : Worlds
  /- May-diverge: narrowing may turn this from true to false, but
     refinement never introduces divergence. A summary with empty
     falls is partially complete even when exits is false. -/
  diverges : Bool := Bool.false
  /- Assert obligations that could not be discharged by the splits:
     each recorded assumption is a proof debt (caller contracts, spec
     editor claims); the certificate is RELATIVE to them. Discharged
     asserts (impossible false-worlds) leave no trace. -/
  assumes : List «String»
  deriving Repr

/-- Legacy total-correctness predicate: every world exits (returns),
    none falls. NOT the judgment anymore (see partialTerminal); kept
    only where an exit bit is still proven honestly. -/
def terminal (f : Flows) : Bool :=
  f.exits && f.falls.isEmpty

/-- THE judgment: partial-correctness terminality — no finite path
    falls off the end. A path may diverge; it need not exit. -/
def partialTerminal (f : Flows) : Bool :=
  f.falls.isEmpty

inductive TCResult where
  | flows (f : Flows)
  | reject (site : Instr) (why : «String»)
  deriving Repr

/- Can evaluating this expression exit the frame abruptly? True
    exactly when it contains a call/imeth whose completion judgement
    lists throw. -/
mutual
def exprCanThrow (sigs : SigTable) : Expr → Bool
  -- arguments are ?-wrapped: a throwing ARG aborts the caller
  -- before the callee is entered (ES never delivers throws as args)
  | .call f as => complCanThrow (sigCompls sigs f) || exprsCanThrow sigs as
  | .imeth nm recv args =>
      complCanThrow (mopResult nm) || exprCanThrow sigs recv
        || exprsCanThrow sigs args
  | .isObject e | .isNotObject e | .isNotUndefined e | .hasCall e
  | .hasCtor e | .isU e | .isBoolVal _ e | .isStrVal _ e
  | .isNullOrUnd e | .isNull e | .isType _ e | .hasField _ e
  | .isNormalC e | .isThrowC e | .isCompletion e | .complValue e
  | .completionOf e =>
      exprCanThrow sigs e
  | .listE es => exprsCanThrow sigs es
  | _ => Bool.false
termination_by e => sizeOf e

def exprsCanThrow (sigs : SigTable) : List Expr → Bool
  | [] => Bool.false
  | e :: es => exprCanThrow sigs e || exprsCanThrow sigs es
termination_by es => sizeOf es
end

/-- The kEval summary of a call skips the self-test dust; record the
    abrupt exit the dust would take (for judgement consistency). -/
def markThrow (sigs : SigTable) (ex : Expr) : TCResult → TCResult :=
  fun res => match res with
  | .flows fr =>
      .flows { fr with throws := fr.throws || exprCanThrow sigs ex }
  | r => r

/- ## Stack operations -/

/-- Pop one slot, demanding every atom below the upper bound T. -/
def popTy (T : Ty) (σ : List Ty) : Option (List Ty) :=
  match σ with
  | ts :: σ' => if tmoves ts T then some σ' else none
  | [] => none

def popA (t : VTy) (σ : List Ty) : Option (List Ty) := popTy [t] σ

def popAObj (σ : List Ty) : Option (List Ty) :=
  (popA (.anyValue (.obj Bool.true)) σ).orElse
    (fun _ => popA (.anyValue (.obj Bool.false)) σ)

def popTyN : Nat → Ty → List Ty → Option (List Ty)
  | 0, _, σ => some σ
  | k + 1, t, σ =>
      match popTy t σ with
      | some σ' => popTyN k t σ'
      | none => none

/- Argument check: the top n stack types REVERSED (the machine pushes
    args in order, so the top is the LAST argument) are pointwise
    below the callee's parameters. -/
def popArgs (ps σ : List Ty) : Bool :=
  σ.length ≥ ps.length && leTy (σ.take ps.length).reverse ps

def primTys (p : Prim) : Option (Ty × Ty) :=
  match p with
  | .pThrowC => none                     -- t ↦ throw completion, inline
  | .pWrapC => none                      -- t ↦ complN t, inline
  | .pUnwrapC => none                    -- complN t ↦ t, inline (typeOfE .complValue)
  | .pIsNormalC | .pIsThrowC | .pIsCompletion => none  -- correlated split, inline
  | .pIsObj | .pIsNotObj | .pIsNotU | .pHasCall | .pHasCtor | .pIsU
  | .pIsTrue | .pIsFalse | .pNullOrUnd | .pIsNull
  | .pIsType _ | .pHasField _ | .pIsStr _ => some (anyT, [.anyValue .bool])
  | .pDescField _ =>
      -- uniform: the receiver-side descent (GetOwnProperty's union)
      -- carries the precision; the field read is loose here. (The
      -- per-name refinement was unprovable for abstract names: the
      -- string-match in primTys cannot reduce.)
      some (anyT, anyT)
  | .pPred _ _ => none                      -- fused in kTestVar

/- ## Shape tests: the flat type a test's THEN side asserts -/

def typeMask : «String» → Ty
  | "Boolean" => [.anyValue .bool]
  | "Number" => [.anyValue .num]
  | "String" => [.anyValue .str]
  | _ => []        -- no such constructor in our universe

def testType : Expr → Option Ty
  | .isObject _ => some objT
  | .isNotObject _ => some (anyOf (anyTags.filter (fun c => !c.isObj)))
  | .isU _ => some [.anyValue .undef]
  | .isNotUndefined _ => some (anyOf (anyTags.filter (fun c => c != .undef)))
  | .isNull _ => some [.anyValue .null]
  | .isNullOrUnd _ => some [.anyValue .undef, .anyValue .null]
  | .isBoolVal b _ => some [.isValue (.boolean b)]
  | .isStrVal s _ => some [.isValue (.str s)]
  | .isType ty _ => some (typeMask ty)
  | .varNotPresent _ => some [.notPresent]
  | _ => none

/-- The correlated-predicate stratum: these AO names fuse into
    kTestVar (machine + checker agree on exactly this test). -/
def fusedPred (f : «String») : Bool :=
  f == "IsDataDescriptor" || f == "IsAccessorDescriptor" || f == "IsCallable"

/-- The THEN-type of a fused variable test (per Prim). none = no
    refinement (undecided predicate: plain boolean push). -/
def testTypeP : Prim → Option Ty
  | .pIsObj => some objT
  | .pIsNotObj => some (anyOf (anyTags.filter (fun c => !c.isObj)))
  | .pIsU => some [.anyValue .undef]
  | .pIsNotU => some (anyOf (anyTags.filter (fun c => c != .undef)))
  | .pIsNull => some [.anyValue .null]
  | .pNullOrUnd => some [.anyValue .undef, .anyValue .null]
  | .pIsTrue => some [.isValue (.boolean Bool.true)]
  | .pIsFalse => some [.isValue (.boolean Bool.false)]
  | .pIsStr s => some [.isValue (.str s)]
  | .pIsType s => some (typeMask s)
  | _ => none

/-- The variable a shape test inspects, if any. -/
def testedVar : Expr → Option «String»
  | .isObject (.nv x) | .isNotObject (.nv x) | .isU (.nv x)
  | .isNotUndefined (.nv x) | .isNull (.nv x) | .isNullOrUnd (.nv x)
  | .isBoolVal _ (.nv x) | .isStrVal _ (.nv x) | .isType _ (.nv x)
  | .varNotPresent x => some x
  | _ => none

/- Hand-rolled sequence fuel: the kIte arms recurse on (branch ++ rest),
    which the auto-generated sizeOf cannot compare across the append. -/

/- ## Sequence fuel (termination measure for checkSeq) -/

mutual
def efuel : Expr → Nat
  | .nv _ | .const _ | .nat _ | .varNotPresent _ => 1
  | .isObject e | .isNotObject e | .isNotUndefined e | .hasCall e
  | .hasCtor e | .isU e | .isBoolVal _ e | .isStrVal _ e
  | .isNullOrUnd e | .isNull e | .isType _ e | .hasField _ e
  | .isNormalC e | .isThrowC e | .isCompletion e | .complValue e
  | .completionOf e | .ifield _ e => efuel e + 1
  | .call _ as => (as.map efuel).sum + 2
  | .imeth _ r as => efuel r + (as.map efuel).sum + 2
  | .listE es => (es.map efuel).sum + 2

def ifuel : Instr → Nat
  | .kEval e => efuel e + 1
  | .kIte t e => sfuel t + sfuel e + 2
  | .kRepeatWhile _ b | .kRepeatTest _ b => sfuel b + 2
  | .kForStart _ b => sfuel b + 4
  -- the simulation of a concrete elems list costs one kEval/kSet/body
  -- block per element; the fuel scales accordingly (structural on the
  -- elems, dominated by the body's fuel)
  | .kForBody _ vs b => (sfuel b + 3) * (vs.length + 2) + 1
  | _ => 1

def sfuel : List Instr → Nat
  | [] => 0
  | i :: rest => ifuel i + sfuel rest
end

theorem sfuel_cons (i : Instr) (rest : List Instr) :
    sfuel (i :: rest) = ifuel i + sfuel rest := rfl

theorem sfuel_append (t rest : List Instr) :
    sfuel (t ++ rest) ≤ sfuel t + sfuel rest := by
  induction t with
  | nil => simp [sfuel]
  | cons a t ih => simp only [List.cons_append, sfuel] at *; omega

theorem efuel_pos (e : Expr) : 1 ≤ efuel e := by
  cases e <;> simp only [efuel, List.map_cons, List.sum_cons, List.sum_nil] at * <;> omega

/-- Lookup-congruent environments type expressions identically:
    typeOfE reads Γ only through tyLookup. This is the congruence
    layer's base — it feeds the checkSeq lookup-congruence, which
    in turn transfers envStable stability to the joined worlds
    (the fuel-domination layer's key step). -/
theorem typeOfE_congr (sigs : SigTable) {Γ1 Γ2 : TyEnv}
    (h : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x) :
    ∀ (e : Expr), typeOfE sigs Γ1 e = typeOfE sigs Γ2 e := by
  intro e
  have hfuel : ∀ (as : List Expr) (a : Expr), a ∈ as →
      efuel a ≤ (as.map efuel).sum := by
    intro as
    induction as with
    | nil => intro a ha; exact absurd ha (by simp)
    | cons b bs ih =>
        intro a ha
        rcases List.mem_cons.mp ha with heq | hmem
        · subst heq
          exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih a hmem) (Nat.le_add_left _ _)
  have key : ∀ (n : Nat) (e : Expr), efuel e ≤ n →
      typeOfE sigs Γ1 e = typeOfE sigs Γ2 e := by
    intro n
    induction n with
    | zero => intro e he; exact absurd he (by have := efuel_pos e; omega)
    | succ n ih =>
        intro e he
        match e with
        | .nv x => simp only [typeOfE]; exact h x
        | .nat _ => simp only [typeOfE]
        | .const v => cases v <;> simp only [typeOfE]
        | .varNotPresent _ => simp only [typeOfE]
        | .isNormalC _ | .isThrowC _ | .isCompletion _ =>
            rw [typeOfE, typeOfE]

        | .complValue e' =>
            have hrec := ih e' (by simp only [efuel] at he ⊢; omega)
            simp only [typeOfE, hrec]
        | .completionOf e' =>
            have hrec := ih e' (by simp only [efuel] at he ⊢; omega)
            simp only [typeOfE, hrec]
        | .isObject e' | .isNotObject e' | .isNotUndefined e'
        | .hasCall e' | .hasCtor e' | .isU e' | .isNullOrUnd e'
        | .isNull e' | .ifield _ e' =>
            have hrec := ih e' (by simp only [efuel] at he ⊢; omega)
            simp only [typeOfE, hrec]
        | .isBoolVal _ e' | .isStrVal _ e' | .isType _ e'
        | .hasField _ e' =>
            have hrec := ih e' (by simp only [efuel] at he ⊢; omega)
            simp only [typeOfE, hrec]
        | .call f as =>
            have hlist : typesOf sigs Γ1 as = typesOf sigs Γ2 as := by
              induction as with
              | nil => simp only [typesOf]
              | cons a as' ihas =>
                  have hhead := ih a
                    (Nat.le_trans (hfuel (a :: as') a (List.mem_cons_self ..))
                      (by simp only [efuel] at he; omega))
                  have htail := ihas (by
                    simp only [efuel, List.map_cons, List.sum_cons] at he ⊢; omega)
                  simp only [typesOf, hhead, htail]
            simp only [typeOfE, hlist]
        | .imeth nm recv args =>
            have hrecv := ih recv (by simp only [efuel] at he ⊢; omega)
            have hlist : typesOf sigs Γ1 args = typesOf sigs Γ2 args := by
              induction args with
              | nil => simp only [typesOf]
              | cons a as' ihas =>
                  have hhead := ih a
                    (Nat.le_trans (hfuel (a :: as') a (List.mem_cons_self ..))
                      (by simp only [efuel] at he; omega))
                  have htail := ihas (by
                    simp only [efuel, List.map_cons, List.sum_cons] at he ⊢; omega)
                  simp only [typesOf, hhead, htail]
            simp only [typeOfE, hrecv, hlist]
        | .listE es =>
            have hlist : typesOf sigs Γ1 es = typesOf sigs Γ2 es := by
              induction es with
              | nil => simp only [typesOf]
              | cons a es' ihas =>
                  have hhead := ih a
                    (Nat.le_trans (hfuel (a :: es') a (List.mem_cons_self ..))
                      (by simp only [efuel] at he; omega))
                  have htail := ihas (by
                    simp only [efuel, List.map_cons, List.sum_cons] at he ⊢; omega)
                  simp only [typesOf, hhead, htail]
            simp only [typeOfE, hlist]
  exact key (efuel e) e (Nat.le_refl _)

/-- The argument-list congruence (the mutual partner). -/
theorem typesOf_congr (sigs : SigTable) {Γ1 Γ2 : TyEnv}
    (h : ∀ x, tyLookup Γ1 x = tyLookup Γ2 x) :
    ∀ (es : List Expr), typesOf sigs Γ1 es = typesOf sigs Γ2 es := by
  intro es
  induction es with
  | nil => simp only [typesOf]
  | cons e es' ih =>
      simp only [typesOf, typeOfE_congr sigs h e, ih]

theorem ifuel_pos (i : Instr) : 1 ≤ ifuel i := by
  cases i with
  | kEval e => simp only [ifuel]; have := efuel_pos e; omega
  | kIte t e => simp only [ifuel]; omega
  | kRepeatWhile c b | kRepeatTest c b => simp only [ifuel]; omega
  | kForStart x b | kForBody x vs b => simp only [ifuel]; omega
  | kPrim1 p => cases p <;> simp only [ifuel] <;> omega
  | kCall f n => simp only [ifuel]; omega
  | kSet x => simp only [ifuel]; omega
  | kPop => simp only [ifuel]; omega
  | kAssert => simp only [ifuel]; omega
  | kRet => simp only [ifuel]; omega
  | kTest => simp only [ifuel]; omega
  | kUnwrap => simp only [ifuel]; omega
  | kIMeth nm n => simp only [ifuel]; omega
  | kMkList n => simp only [ifuel]; omega
  | kNewSlot sn => simp only [ifuel]; omega
  | kTestVar x p => cases p <;> simp only [ifuel] <;> omega

theorem sfuel_cons_gt (i : Instr) (rest : List Instr) :
    sfuel rest < sfuel (i :: rest) := by
  rw [sfuel_cons]
  have := ifuel_pos i
  omega

mutual
def instrsWrites : List Instr → List «String»
  | [] => []
  | i :: rest => eraseDups (instrWrites i ++ instrsWrites rest)
termination_by is => sizeOf is

def instrWrites : Instr → List «String»
  | .kSet x => [x]
  | .kIte t e => eraseDups (instrsWrites t ++ instrsWrites e)
  | .kRepeatWhile _ body => instrsWrites body
  | .kRepeatTest _ body => instrsWrites body
  | .kForStart x body => x :: instrsWrites body
  | .kForBody x _ body => x :: instrsWrites body
  | _ => []
termination_by i => sizeOf i
end

/-- The kIte arms recurse on (branch ++ rest). -/
theorem sfuel_ite_append_true (t e rest : List Instr) :
    sfuel (t ++ rest) < sfuel (.kIte t e :: rest) := by
  have h1 := sfuel_append t rest
  have h2 : sfuel t < sfuel t + sfuel e + 2 := by omega
  show sfuel (t ++ rest) < sfuel t + sfuel e + 2 + sfuel rest
  omega

theorem sfuel_ite_append_false (t e rest : List Instr) :
    sfuel (e ++ rest) < sfuel (.kIte t e :: rest) := by
  have h1 := sfuel_append e rest
  show sfuel (e ++ rest) < sfuel t + sfuel e + 2 + sfuel rest
  omega

/-- The 1-for-1 binder-test rewrites: kEval (isX (nv x)) > kTestVar x p. -/
theorem sfuel_testvar_lt (e : Expr) (x : «String») (p : Prim)
    (h : efuel e = 2) (rest : List Instr) :
    sfuel (.kTestVar x p :: rest) < sfuel (.kEval e :: rest) := by
  simp only [sfuel, ifuel, h]
  omega

/-- A completion-only slot (no bare atoms). kTest accepts only
    these, mirroring the machine's loud fall on bare values. -/
def complOnly : Ty → Bool
  | [] => Bool.true
  | a :: rest =>
      (match a with
       | .complN _ | .complT => Bool.true
       | _ => Bool.false) && complOnly rest

/-- Split a slot type by completion kind: the normal side (complN
    atoms, payloads kept) and the throw side. -/
def complNormals (t : Ty) : Ty :=
  t.filterMap (fun a => match a with | .complN p => some (.complN p) | _ => none)

def complHasThrow (t : Ty) : Bool :=
  t.any (fun a => match a with | .complT => Bool.true | _ => Bool.false)

/-- The payloads of a complN-ONLY slot (none if any atom is not a
    normal completion). -/
def unwrapSlot : Ty → Option Ty
  | [] => some []
  | .complN p :: rest => (unwrapSlot rest).map (fun ps => p :: ps)
  | _ :: _ => none

/-- The complN-wrapping of a BARE-only slot (none if any atom is a
    completion). -/
def bareSlot : Ty → Option Ty
  | [] => some []
  | a :: rest =>
      match isBareVTy a with
      | Bool.true => (bareSlot rest).map (fun ps => a :: ps)
      | Bool.false => none

/-- Step ONE world through one stack instruction (no control flow).
    Fails (none) on shape mismatch; the completion test (kTest)
    splits by completion kind — the same fork machinery as the Γ
    splits, applied to the slot. -/
def step1 (sigs : SigTable) (i : Instr) (w : World) : Option Worlds :=
  match i with
  | .kPrim1 .pWrapC =>
      -- wrap-IF-BARE (machine-aligned: a completion flows through
      -- unchanged; a bare value gets a fresh normal completion).
      -- compl-pure slots: identity; bare-only slots: complN-wrap;
      -- mixed: reject (machine-visible ambiguity, never pushed).
      match w.σ with
      | t :: σ' =>
          if complOnly t then some [{ w with σ := t :: σ' }]
          else (bareSlot t).map (fun wt =>
            [{ w with σ := wt.map VTy.complN :: σ' }])
      | [] => none
  | .kPrim1 .pThrowC =>
      match w.σ with
      | _ :: σ' => some [{ w with σ := [VTy.complT] :: σ' }]
      | [] => none
  | .kPrim1 p =>
      match primTys p with
      | some (tin, tout) =>
          match popTy tin w.σ with
          | some σ' => some [{ w with σ := tout :: σ' }]
          | none => none
      | none => some [w]
  | .kCall f n =>
      match sigFind sigs f with
      | none => none
      | some (ps, retj) =>
          match (ps.length == n) || (ps.length == n + 1) with
          | false => none
          | true =>
              match popArgs (if ps.length == n then ps else ps.take n) w.σ with
              | false => none
              | true => some [{ w with σ := complTy retj :: w.σ.drop n }]
  | .kSet x =>
      match w.σ with
      | t :: σ' => some [{ w with Γ := (x, t) :: w.Γ, σ := σ' }]
      | [] => none
  | .kPop =>
      match w.σ with
      | _ :: σ' => some [{ w with σ := σ' }]
      | [] => none
  | .kTest =>
      -- peek the top slot: split by completion kind, push the
      -- verdict. The machine is LOUD unless the top is a
      -- completion, so acceptance requires a completion-only slot -
      -- a possibly-bare slot is a loud run and rejects here.
      match w.σ with
      | t :: σ' =>
          if complOnly t then
            match (match complNormals t with
                   | [] => []
                   | _ => [{ w with σ := [.isValue (.boolean Bool.false)] :: complNormals t :: σ' }])
                ++ (match complHasThrow t with
                    | Bool.true => [{ w with σ := [.isValue (.boolean Bool.true)] :: [VTy.complT] :: σ' }]
                    | Bool.false => []) with
            | [] => none
            | ws => some ws
          else none
      | [] => none
  | .kUnwrap =>
      match w.σ with
      | t :: σ' => (unwrapSlot t).map (fun ps => [{ w with σ := ps :: σ' }])
      | [] => none
  | .kIMeth nm n =>
      match mopArity nm == some n with
      | false => none
      | true =>
          match popTyN n anyT w.σ with
          | none => none
          | some σ' =>
              match popAObj σ' with
              | none => none
              | some σ'' =>
                  some [{ w with σ := complTy (mopResult nm) :: σ'' }]
  | .kMkList n =>
      match popTyN n anyT w.σ with
      | some σ' => some [{ w with σ := [.anyValue .list] :: σ' }]
      | none => none
  | .kNewSlot sn =>
      match slotOfName sn with
      | none => none
      | some _ =>
          match popTy anyT w.σ with
          | some σ' => some [{ w with σ := objT :: σ' }]
          | none => none
  | _ => some [w]

/-- IsCallable per-atom verdict. Object-class tags carry the
    heap-derived callability bit directly; an exact object location is
    resolved through the heap-callability typing. -/
def isCallableAtom (η : HeapCallableTy) : VTy → Bool
  | .anyValue (.obj callable) => callable
  | .isValue (.obj loc) => η loc
  | _ => Bool.false

/-- Correlated predicate tests. Native deciders are total: a nonmatching
    atom means the predicate is false, not undecided. -/
def predDecide (η : HeapCallableTy) (f : «String») : Option (VTy → Bool) :=
  match f with
  | "IsDataDescriptor" =>
      some (fun t => match t with
        | .desc fs => fs.any (fun fld => fData.contains fld)
        | _ => Bool.false)
  | "IsAccessorDescriptor" =>
      some (fun t => match t with
        | .desc fs => fs.any (fun fld => fAcc.contains fld)
        | _ => Bool.false)
  | "IsCallable" => some (isCallableAtom η)
  | _ => none

/-- Split ONE world at a shape test of x with then-type T. -/
def split1 (x : «String») (T : Ty) (w : World) : Worlds :=
  match tyLookup w.Γ x with
  | none => []
  | some S =>
      (match meetTy S T with
       | [] => []
       | _ => { w with Γ := (x, meetTy S T) :: w.Γ, σ := [.isValue (.boolean Bool.true)] :: w.σ } :: [])
      ++ (match removeTy S T with
       | [] => []
       | _ => { w with Γ := (x, removeTy S T) :: w.Γ, σ := [.isValue (.boolean Bool.false)] :: w.σ } :: [])

/-- Split ONE world by a total per-atom predicate decider. -/
def splitP1At (x : «String») (dec : VTy → Bool) (w : World)
    (a : VTy) : Worlds :=
  { w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean (dec a))] :: w.σ } :: []

def splitP1 (x : «String») (dec : VTy → Bool) (w : World) : Worlds :=
  match tyLookup w.Γ x with
  | none => []
  | some S => S.flatMap (splitP1At x dec w)

/-- The fused-predicate split with undecided atoms: an any-desc atom
    can refine to a value on which the descriptor predicates decide
    either way (a data or an accessor descriptor), so it spawns BOTH
    verdict worlds instead of guessing. Forking both verdicts for the
    other predicates on any-desc is merely conservative: they genuinely
    decide false there. -/
def splitP1Und (x : «String») (b : Bool) (dec : VTy → Bool)
    (w : World) : Worlds :=
  match tyLookup w.Γ x with
  | none => []
  | some S => S.flatMap (fun a =>
      match a with
      | .anyValue .desc =>
          [{ w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean b)] :: w.σ },
           { w with Γ := (x, [a]) :: w.Γ, σ := [.isValue (.boolean !b)] :: w.σ }]
      | _ => splitP1At x (fun t => dec t == b) w a)

/- Loop join: every falls-world must come back to a REFINEMENT of
    the loop-entry stack with no parked completion (neutrality). -/
def checkLoopBody (rbody : TCResult) (site : Instr)
    (σ₀ : List Ty) (k : Worlds → TCResult) : TCResult :=
  match rbody with
  | .reject site' why => .reject site' why
  | .flows fb =>
      let neutral := fb.falls.all (fun w =>
        w.σ.length == σ₀.length
          && (List.zip w.σ σ₀).all (fun (t, u) => tmoves t u))
      if neutral then
        match k fb.falls with
        | .flows fr => .flows { exits := fb.exits || fr.exits,
                                throws := fb.throws || fr.throws,
                                falls := fr.falls,
                                assumes := fb.assumes ++ fr.assumes }
        | res => res
      else .reject site "loop body is not stack-neutral"

/-- Result merge for forks: rejection dominates, otherwise the
    summaries combine (exits/throws disjoin, falls/assumes append). -/
def mergeTC : TCResult → TCResult → TCResult
  | .reject s w, _ => .reject s w
  | _, .reject s w => .reject s w
  | .flows f₁, .flows f₂ =>
      .flows { exits := f₁.exits || f₂.exits
             , throws := f₁.throws || f₂.throws
             , falls := f₁.falls ++ f₂.falls
             , diverges := f₁.diverges || f₂.diverges
             , assumes := f₁.assumes ++ f₂.assumes }

/-- The empty summary (fork-fold identity). -/
def noFlows : TCResult :=
  .flows { exits := Bool.false, throws := Bool.false, falls := [], assumes := [] }

/-- The vacuous OK (conjunction seed): the empty index set accepts.
    A bottom (unreachable) slot folds to this. With no paths at all,
    nothing exited — the exit bit stays honest (false). -/
def vacOk : TCResult :=
  .flows { exits := Bool.false, throws := Bool.false, falls := [], assumes := [] }

/-- Fork fold over CONCRETE successor worlds: an empty successor set
    is a stuck (or unreachable) world and rejects — it is the dual
    of the vacuous-OK seed: an empty SUCCESSOR SET is stuck, an
    empty VERDICT SLOT is unreachable. -/
def forkTC (site : Instr) (ws : Worlds) (k : World → TCResult) : TCResult :=
  match ws with
  | [] => .reject site "empty fork (stuck or unreachable world)"
  | _ => ws.foldl (fun acc u => mergeTC acc (k u)) noFlows

/-- Record an undischarged assert as proof debt on the result. -/
def markDebt (why : «String») : TCResult → TCResult :=
  fun res => match res with
  | .flows f => .flows { f with assumes := why :: f.assumes }
  | r => r

def boolOnlyTrue (t : Ty) : Bool :=
  t.any (isBoolSing Bool.true) && t.all (isBoolSing Bool.true)

def boolOnlyFalse (t : Ty) : Bool :=
  t.any (isBoolSing Bool.false) && t.all (isBoolSing Bool.false)

def boolBranchTC (site : Instr) (ts : Ty)
    (trueResult falseResult : TCResult) : TCResult :=
  ts.foldl (fun acc a =>
    mergeTC acc
      (match a with
       | .isValue (.boolean Bool.true) => trueResult
       | .isValue (.boolean Bool.false) => falseResult
       | .anyValue .bool => mergeTC trueResult falseResult
       | _ => .reject site "loop verdict is not boolean"))
    vacOk

def checkRepeatWhileCore (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr)
    (entryTy : Option Ty) (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult) : TCResult :=
  match w.σ with
  | [] =>
      match entryTy with
      | none => .reject (.kRepeatWhile c body) "loop condition is not boolean"
      | some t =>
          if tmoves t [.anyValue .bool] then
            let writes := instrsWrites body
            match bodyEntry with
            | .reject site why => .reject site why
            | .flows fb =>
                if worldsStacksEmpty fb.falls then
                  let J :=
                    { w with Γ := genericJoinEnv w.η w.Γ fb.falls writes }
                  match typeOfE sigs J.Γ c with
                  | none =>
                      .reject (.kRepeatWhile c body)
                        "loop condition is not boolean at invariant"
                  | some tj =>
                      if tmoves tj [.anyValue .bool] then
                        match bodyInvariant with
                        | .reject site why => .reject site why
                        | .flows fj =>
                            if worldsStacksEmpty fj.falls &&
                                envGenericStable w.η J.Γ fj.falls writes then
                              let mayReenter := !boolOnlyFalse tj
                              let falseResult :=
                                if boolOnlyTrue tj then
                                  .flows { exits := Bool.false
                                         , throws := Bool.false
                                         , falls := []
                                         , diverges := Bool.false
                                         , assumes := [] }
                                else tailInvariant ()
                              match falseResult with
                              | .reject site why => .reject site why
                              | .flows fr =>
                                  .flows
                                    { exits := fj.exits || fr.exits
                                    , throws := fj.throws || fr.throws
                                    , falls :=
                                        if boolOnlyTrue tj then []
                                        else fr.falls
                                    , diverges :=
                                        fj.diverges || fr.diverges ||
                                          (mayReenter && !fj.falls.isEmpty)
                                    , assumes := fj.assumes ++ fr.assumes }
                            else
                              .reject (.kRepeatWhile c body)
                                "loop invariant is not stable"
                      else
                        .reject (.kRepeatWhile c body)
                          "loop condition is not boolean at invariant"
                else
                  .reject (.kRepeatWhile c body)
                    "loop body is not stack-neutral"
          else .reject (.kRepeatWhile c body) "loop condition is not boolean"
  | _ => .reject (.kRepeatWhile c body) "loop entry stack is not empty"

def checkRepeatWhileAux (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr)
    (entryTy : Option Ty) (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult) : TCResult :=
  match w.σ with
  | [] =>
      match entryTy with
      | none => .reject (.kRepeatTest c body) "loop condition is not boolean"
      | some t =>
          let tn := normalizeTy w.η t
          if tmoves tn [.anyValue .bool] then
            boolBranchTC (.kRepeatTest c body) tn
              (checkRepeatWhileCore sigs r w c body rest (some tn)
                bodyEntry bodyInvariant tailEntry tailInvariant)
              (tailEntry ())
          else .reject (.kRepeatTest c body) "loop condition is not boolean"
  | _ => .reject (.kRepeatTest c body) "loop entry stack is not empty"

def checkRepeatTestAux (sigs : SigTable) (r : Ty) (w : World)
    (c : Expr) (body rest : List Instr) (ts : Ty)
    (bodyEntry bodyInvariant : TCResult)
    (tailEntry tailInvariant : Unit → TCResult) : TCResult :=
  boolBranchTC (.kRepeatTest c body) ts
    (match typeOfE sigs w.Γ c with
     | none => checkRepeatWhileCore sigs r w c body rest none
         bodyEntry bodyInvariant tailEntry tailInvariant
     | some t => checkRepeatWhileCore sigs r w c body rest
         (some (normalizeTy w.η t)) bodyEntry bodyInvariant
         tailEntry tailInvariant)
    (tailEntry ())


/-- The for-each loop discipline (mirrors checkRepeatWhileCore): the
    body is checked once at the entry with the loop variable at the
    bare top; every body-written variable (the loop variable included)
    is then joined to the bare top and the body is RE-CHECKED at the
    join — the re-entry invariant covering every later iteration
    (later iterations enter below the join: the loop variable is
    rebound below anyT before each run, the other written variables
    drift below their joined bindings). The tail is checked at the
    invariant. Both body checks must fall through stack-neutral. The
    three sub-results are PARAMETERS (the caller computes them; see
    the kForStart/kForBody arms) — this combinator is pure. -/
def checkForCore (r : Ty) (w₀ : World) (x : «String») (body rest : List Instr)
    (site : Instr) (bodyEntry bodyInvariant tailInvariant : TCResult) : TCResult :=
  match bodyEntry with
  | .reject s why => .reject s why
  | .flows fb =>
      if worldsStacksEmpty fb.falls then
        match bodyInvariant with
        | .reject s why => .reject s why
        | .flows fj =>
            if worldsStacksEmpty fj.falls
                && envGenericStable w₀.η
                    (genericJoinEnv w₀.η w₀.Γ fb.falls (x :: instrsWrites body)) fj.falls
                    (x :: instrsWrites body) then
              match tailInvariant with
              | .flows fr => .flows
                  { exits := fb.exits || fj.exits || fr.exits
                  , throws := fb.throws || fj.throws || fr.throws
                  , falls := fr.falls
                  , assumes := fb.assumes ++ fj.assumes ++ fr.assumes }
              | res => res
            else .reject site "loop invariant is not stable"
      else .reject site "loop body is not stack-neutral"

/-- The loop-invariant join of ONE round's falls: each WRITTEN
    variable's binding is the JOIN TYPE unbound | bound — notPresent
    is ALWAYS in the join, so both the unbound world (notPresent)
    and the bound worlds (the cur and the gen atoms) sit below it,
    and a later presence test splits into BOTH branches: every if
    after the loop is checked. (Without this, unbound is NOT a
    subtype of bound — the presence test observes the difference.)
    Variables the body does not write are untouched: the body only
    refines them, and the refinement stays below the invariant by
    covariance. -/
def loopJoinEnv (η : HeapCallableTy) (Γ : TyEnv) (falls : Worlds)
    (xs : List «String») : TyEnv :=
  let joined := xs.filterMap (fun x =>
    let ts := falls.flatMap (fun u =>
      match tyLookup u.Γ x with
      | some t => [t]
      | none => [])
    let cur := (tyLookup Γ x).getD []
    some (x, eraseDups (VTy.notPresent :: cur ++ generalizeTy η ts.flatten)))
  joined ++ Γ

/-- Pointwise lookup equality of two environments (the fixed-point
    test: the join changed no binding). -/
def envStable (Γ' Γ : TyEnv) : Bool :=
  (Γ' ++ Γ).all (fun (x, _) => tyLookup Γ' x == tyLookup Γ x)

/-- LEX pair fact for the simulation's cross-calls: the primary at
    most equal, the secondary strictly positive. -/
theorem lex_pair_left_of_le {a b c : Nat} (h : a ≤ b) (hc : 0 < c) :
    Prod.Lex (fun a₁ a₂ => a₁ < a₂) (fun a₁ a₂ => a₁ < a₂) (a, 0) (b, c) := by
  rcases Nat.lt_or_eq_of_le h with h' | heq
  · exact Prod.Lex.left _ _ h'
  · subst heq
    exact Prod.Lex.right _ hc

/- ## The round combinators (the fixed-iteration loop's layer).

    The single round: check the body at the env, join the falls
    into it. The fixed-iteration loop iterates THIS round a
    design bound of times — no fuel parameter, no fuel-0, no
    "did not stabilize" verdict: the bound's stability theorem
    guarantees the exit. -/

/-- The per-variable atom set of an environment. -/
def envAtoms (Γ : TyEnv) (x : «String») : List VTy :=
  (tyLookup Γ x).getD []

/-- The n-fold round iteration. -/
def iterRound (step : TyEnv → TyEnv) : Nat → TyEnv → TyEnv
  | 0, Γ => Γ
  | n + 1, Γ => step (iterRound step n Γ)

/-- THE ITERATION'S CONGRUENCE (purely combinatorial): if the
    single round is lookup-congruent (at every pair of
    lookup-equal inputs), the k-fold iteration is
    lookup-congruent at the SAME k. No body-level hypothesis —
    the round's congruence is the hypothesis; its body-level
    discharge (the resCongr at all pairs) is exactly what the
    SR induction's motive3 carries. -/
theorem iterRound_lookup_congr {step : TyEnv → TyEnv}
    (hrnd : ∀ (Γ1 Γ2 : TyEnv),
      (∀ x, tyLookup Γ1 x = tyLookup Γ2 x) →
      ∀ x, tyLookup (step Γ1) x = tyLookup (step Γ2) x) :
    ∀ (k : Nat) (Γ1 Γ2 : TyEnv),
      (∀ x, tyLookup Γ1 x = tyLookup Γ2 x) →
      ∀ x, tyLookup (iterRound step k Γ1) x
          = tyLookup (iterRound step k Γ2) x := by
  intro k
  induction k with
  | zero => intro Γ1 Γ2 hlk x; exact hlk x
  | succ k ih =>
      intro Γ1 Γ2 hlk x
      show tyLookup (step (iterRound step k Γ1)) x
          = tyLookup (step (iterRound step k Γ2)) x
      exact hrnd _ _ (ih Γ1 Γ2 hlk) x

mutual
/-- The atoms syntactically present in an instruction — the
    constants it evaluates and the element lists it re-arms. -/
def instrAtoms : Instr → List VTy
  | .kEval (.const v) => [VTy.isValue v]
  | .kIte t e => instrsAtoms t ++ instrsAtoms e
  | .kRepeatWhile _ body | .kRepeatTest _ body => instrsAtoms body
  | .kForStart _ body => instrsAtoms body
  | .kForBody _ elems body =>
      (elems.map typeOfV) ++ instrsAtoms body
  | _ => []
termination_by i => sizeOf i

/-- The body's syntactic atom universe. -/
def instrsAtoms : List Instr → List VTy
  | [] => []
  | i :: rest => instrAtoms i ++ instrsAtoms rest
termination_by is => sizeOf is
end

/-- The distinct atom types in play in the BODY — each distinct
    atom is one arrival wave's seed. The bound is INDEPENDENT of
    the entry environment: the loop's stabilization headroom is
    a property of the body alone (which variables it writes,
    which atom universe it manipulates) — and the body is the
    same at every round and at every pair of congruent worlds. -/
def bigTypes (body : List Instr) : List VTy :=
  eraseDups (instrsAtoms body)

/-- The design bound: a wave of (|writes| + 1) rounds per
    distinct big type — the wave-serialized atom arrival. The
    +1 on the type count is the floor: the bound never
    degenerates (always ≥ |writes| + 1). -/
def bigBound (body : List Instr) : Nat :=
  ((instrsWrites body).length + 1) * ((bigTypes body).length + 1)

mutual
def checkSeq : SigTable → Ty → World → List Instr → TCResult
  | _, _, w, [] => .flows { exits := Bool.false, throws := Bool.false, falls := [w], assumes := [] }
  | _, r, w, .kRet :: _ =>
      -- the frame returns its top: a completion (complN payload ⊑
      -- r's payloads, or complT when r declares throw)
      match w.σ with
      | t :: σ' =>
          if tmoves t r then
            .flows { exits := Bool.true,
                     throws := complHasThrow t,
                     falls := [], assumes := [] }
          else
            .reject .kRet ("kRet: payload does not match the frame's destiny r: "
              ++ toString (toString (repr t) ++ toString (repr w.σ)))
      | [] =>
          .reject .kRet ("kRet: payload does not match the frame's destiny r: "
            ++ toString (toString (repr w.σ)))
  | sigs, r, w, .kIte t e :: rest =>
      -- dispatch per VERDICT ATOM of the top slot: true checks a
      -- then-world, false an else-world, a bool-union spawns both
      -- (fork), any other atom rejects. The atom judgements combine
      -- with a mergeTC fold — reject-dominating, so the fold IS the
      -- conjunction — seeded with the vacuous OK: the empty slot is
      -- the bottom type (unreachable) and accepts vacuously, exactly
      -- as a conjunction over an empty index set does.
      match w.σ with
      | [] => .reject (.kIte t e) "kIte: verdict is not boolean"
      | ts :: σ' =>
          ts.foldl (fun acc a =>
            mergeTC acc
              (match a with
               | .isValue (.boolean Bool.true) =>
                   checkSeq sigs r { w with σ := σ' } (t ++ rest)
               | .isValue (.boolean Bool.false) =>
                   checkSeq sigs r { w with σ := σ' } (e ++ rest)
               | .anyValue .bool =>
                   mergeTC (checkSeq sigs r { w with σ := σ' } (t ++ rest))
                     (checkSeq sigs r { w with σ := σ' } (e ++ rest))
               | _ => .reject (.kIte t e) "kIte: verdict is not boolean"))
            vacOk
  | sigs, r, w, .kEval (.varNotPresent x) :: rest =>
      -- presence test: unbound means NOT present (verdict true);
      -- a binding splits (then: notPresent, else: the alternatives)
      match tyLookup w.Γ x with
      | none => checkSeq sigs r { w with σ := [.isValue (.boolean Bool.true)] :: w.σ } rest
      | some _ =>
          forkTC (.kEval (.varNotPresent x)) (split1 x [.notPresent] w)
            (fun u => checkSeq sigs r u rest)
  | sigs, r, w, .kEval (.isObject (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsObj :: rest)
  | sigs, r, w, .kEval (.isNotObject (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsNotObj :: rest)
  | sigs, r, w, .kEval (.isNotUndefined (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsNotU :: rest)
  | sigs, r, w, .kEval (.isU (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsU :: rest)
  | sigs, r, w, .kEval (.hasCall (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pHasCall :: rest)
  | sigs, r, w, .kEval (.hasCtor (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pHasCtor :: rest)
  | sigs, r, w, .kEval (.isNull (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsNull :: rest)
  | sigs, r, w, .kEval (.isNullOrUnd (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pNullOrUnd :: rest)
  | sigs, r, w, .kEval (.isBoolVal Bool.true (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsTrue :: rest)
  | sigs, r, w, .kEval (.isBoolVal Bool.false (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsFalse :: rest)
  | sigs, r, w, .kEval (.isStrVal s (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x (.pIsStr s) :: rest)
  | sigs, r, w, .kEval (.isNormalC (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsNormalC :: rest)
  | sigs, r, w, .kEval (.isThrowC (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsThrowC :: rest)
  | sigs, r, w, .kEval (.isCompletion (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x .pIsCompletion :: rest)
  | sigs, r, w, .kEval (.isType ty (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x (.pIsType ty) :: rest)
  | sigs, r, w, .kEval (.hasField nm (.nv x)) :: rest =>
      checkSeq sigs r w (.kTestVar x (.pHasField nm) :: rest)
  | sigs, r, w, .kEval (.isBoolVal b (.call f [.nv x])) :: rest =>
      -- the machine fuses exactly the descriptor predicates natively
      if fusedPred f
      then checkSeq sigs r w (.kTestVar x (.pPred f b) :: rest)
      else
        match typeOfE sigs w.Γ (.isBoolVal b (.call f [.nv x])) with
        | none => .reject (.kEval (.isBoolVal b (.call f [.nv x])))
            "ill-typed expression (unbound or bad args)"
        | some t =>
            markThrow sigs (.isBoolVal b (.call f [.nv x]))
              (checkSeq sigs r { w with σ := normalizeTy w.η t :: w.σ } rest)
  | sigs, r, w, .kRepeatWhile c body :: rest =>
      markThrow sigs c <|
        checkRepeatWhileAux sigs r w c body rest
        (typeOfE sigs w.Γ c)
        (checkSeq sigs r w body)
        (checkSeq sigs r
          ({ w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) } : World)
          body)
        (fun _ => checkSeq sigs r w rest)
        (fun _ => checkSeq sigs r
          ({ w with Γ := (genericJoinEnv w.η w.Γ
            (match checkSeq sigs r w body with
             | .flows fb => fb.falls
             | .reject _ _ => []) (instrsWrites body)) } : World)
          rest)
  | sigs, r, w, .kEval ex :: rest =>
      -- summary arm: the call/imeth/list/ifield dust's NET world effect
      -- (args pushed then popped, payload parked then unwrapped) equals
      -- this push; the expansion-step preservation is a net-effect lemma
      match typeOfE sigs w.Γ ex with
      | none => .reject (.kEval ex) "ill-typed expression (unbound or bad args)"
      | some t =>
          markThrow sigs ex
            (checkSeq sigs r { w with σ := normalizeTy w.η t :: w.σ } rest)
  | sigs, r, w, .kTestVar x p :: rest =>
      -- FUSED variable test: the Γ-correlated split site
      match p with
      | .pPred f b =>
          -- the machine's kTestVar pushes (p(env x) == b); the split's
          -- verdicts must be B-ADJUSTED to stay machine-aligned (an
          -- `is false` guard refines the SURVIVING branch to the
          -- predicate's true atoms - e.g. IsCallable(func) is false,
          -- throw: continuing forces func : object).
          match predDecide w.η f with
          | some dec =>
              forkTC (.kTestVar x p)
                (splitP1Und x b dec w)
                (fun u => checkSeq sigs r u rest)
          | none =>
              match tyLookup w.Γ x with
              | none => .reject (.kTestVar x p) "unbound variable"
              | some _ =>
                  checkSeq sigs r { w with σ := [.anyValue .bool] :: w.σ } rest
      | .pIsNormalC | .pIsThrowC =>
          match primDecide p with
          | some dec =>
              forkTC (.kTestVar x p) (splitP1 x dec w)
                (fun u => checkSeq sigs r u rest)
          | none =>
              match tyLookup w.Γ x with
              | none => .reject (.kTestVar x p) "unbound variable"
              | some _ =>
                  checkSeq sigs r { w with σ := [.anyValue .bool] :: w.σ } rest
      | _ =>
          match testTypeP p with
          | some T =>
              forkTC (.kTestVar x p) (split1 x T w)
                (fun u => checkSeq sigs r u rest)
          | none =>
              match tyLookup w.Γ x with
              | none => .reject (.kTestVar x p) "unbound variable"
              | some _ =>
                  checkSeq sigs r { w with σ := [.anyValue .bool] :: w.σ } rest
  | sigs, r, w, .kRepeatTest c body :: rest =>
      match popTy [.anyValue .bool] w.σ with
      | none => .reject (.kRepeatTest c body) "loop verdict is not boolean"
      | some [] =>
          match w.σ with
          | [] => .reject (.kRepeatTest c body) "loop verdict is not boolean"
          | ts :: σ' =>
              let w₀ := { w with σ := σ' }
              checkRepeatTestAux sigs r w₀ c body rest ts
                (checkSeq sigs r w₀ body)
                (checkSeq sigs r
                  ({ w₀ with Γ := (genericJoinEnv w₀.η w₀.Γ
                    (match checkSeq sigs r w₀ body with
                     | .flows fb => fb.falls
                     | .reject _ _ => []) (instrsWrites body)) } : World)
                  body)
                (fun _ => checkSeq sigs r w₀ rest)
                (fun _ => checkSeq sigs r
                  ({ w₀ with Γ := (genericJoinEnv w₀.η w₀.Γ
                    (match checkSeq sigs r w₀ body with
                     | .flows fb => fb.falls
                     | .reject _ _ => []) (instrsWrites body)) } : World)
                  rest)
      | some (_ :: _) => .reject (.kRepeatTest c body) "loop entry stack is not empty"
  | sigs, r, w, .kForStart x body :: rest =>
      -- per VERDICT ATOM of the popped list slot:
      --  * a concrete list (empty or not): the structural simulation
      --    (checkForList) — the empty list needs no special case: the
      --    simulation recurses to checkSeq w₀ rest, the zero-iteration
      --    world, with the loop variable never bound
      --  * the any-list class: the while-loop discipline (checkForCore)
      --  * anything else: reject
      match popA (.anyValue .list) w.σ with
      | none => .reject (.kForStart x body) "for-each over a non-list"
      | some [] =>
          match w.σ with
          | t :: _ =>
              let w₀ := { w with σ := [] }
              t.foldl (fun accA a => mergeTC accA
                (match a with
                 | .isValue (.listV vs) =>
                     -- the concrete atom: the STRUCTURAL SIMULATION. The
                     -- world is an argument of checkSeq, so the popped
                     -- slot's exact list is available here; the measure
                     -- pair (sfuel, secondary) admits the cross-call
                     checkForList sigs r w₀ x body rest vs
                 | .anyValue .list =>
                     mergeTC (checkSeq sigs r w₀ rest)
                       (checkLoopFixed sigs r { w₀ with Γ := (x, anyT) :: w₀.Γ }
                         (x :: instrsWrites body) body rest (.kForStart x body))
                 | _ => .reject (.kForStart x body) "for-each over a non-list")) vacOk
          | [] => .reject (.kForStart x body) "for-each over a non-list"
      | some (_ :: _) => .reject (.kForStart x body) "loop entry stack is not empty"
  | sigs, r, w, .kForBody x elems body :: rest =>
      -- the re-arm: the elems are CONCRETE in the instruction — the
      -- check is the structural simulation of their execution; the
      -- machine's re-arm does not gate the stack (it just expands),
      -- and neither does the simulation
      checkForList sigs r w x body rest elems
  | sigs, r, w, .kAssert :: rest =>
      -- assert, per VERDICT ATOM. The machine continues ONLY on
      -- .boolean true; false and every non-boolean are LOUD. The
      -- certificate may still continue on a non-true VERDICT ATOM
      -- (false or undecided bool) by RECORDING A DEBT: the path is
      -- admitted only relative to the caller's obligation to show
      -- it unreachable. A statically non-boolean atom is not a
      -- failed assertion but a checker/runtime mismatch and
      -- rejects. The fold is the conjunction; the bottom slot is
      -- the vacuous fold (discharged), exactly as in kIte.
      match w.σ with
      | [] => .reject .kAssert "assert: verdict is not boolean"
      | ts :: σ' =>
          ts.foldl (fun acc a =>
            mergeTC acc
              (match a with
               | .isValue (.boolean Bool.true) =>
                   checkSeq sigs r { w with σ := σ' } rest
               | .isValue (.boolean Bool.false) | .anyValue .bool =>
                   markDebt "assert obligation not discharged"
                     (checkSeq sigs r { w with σ := σ' } rest)
               | _ => .reject .kAssert "assert: verdict is not boolean"))
            vacOk
  | sigs, r, w, i :: rest =>
      match step1 sigs i w with
      | none =>
          .reject i ("world stack mismatch: " ++ toString (repr w))
      | some ws' =>
          forkTC i ws' (fun u => checkSeq sigs r u rest)
termination_by _ _ _ is => (sfuel is, 0)
decreasing_by
  all_goals
    first
      | exact Prod.Lex.left _ _ (sfuel_ite_append_true t e rest)
      | exact Prod.Lex.left _ _ (sfuel_ite_append_false t e rest)
      | exact Prod.Lex.left _ _ (sfuel_cons_gt _ _)
      | (apply Prod.Lex.left; simp only [sfuel_cons, ifuel, efuel]; omega)
      | (apply Prod.Lex.left; simp only [sfuel_cons, ifuel]; omega)
      | (apply Prod.Lex.left; simp only [sfuel_cons, ifuel, List.length_cons,
          Nat.mul_succ, Nat.add_assoc]; omega)
      | (exfalso; simp_all)
      | (apply Prod.Lex.left; omega)
      | omega

/-- One concrete round: check the body at the current invariant
    and join the fall worlds into it. -/
def joinRound (η : HeapCallableTy) (sigs : SigTable) (r : Ty)
    (body : List Instr) (writes : List «String») (σ : List Ty)
    (Γ : TyEnv) : TyEnv :=
  match checkSeq sigs r { η := η, Γ := Γ, σ := σ } body with
  | .flows fb => loopJoinEnv η Γ fb.falls writes
  | .reject _ _ => Γ
termination_by (sfuel body + 1, 0)

/-- The loop as a FIXED-ITERATION of the single round: no fuel
    parameter, no fuel-0 reject, no "invariant did not
    stabilize" verdict — the loop cannot reject on stabilization
    grounds by construction. The env iterates the round a design
    bound of times ((|writes| + 1) × |big types|); the stability
    theorem at that bound guarantees the result is the fixpoint,
    so the exit needs no invariant test. The verdict carries the
    last body check's flows, with the tail checked at the
    joined env. -/
def checkLoopFixed (sigs : SigTable) (r : Ty) (w : World)
    (writes : List «String») (body rest : List Instr)
    (site : Instr) : TCResult :=
  let Γstar := iterRound (joinRound w.η sigs r body writes w.σ)
    (bigBound body) w.Γ
  match checkSeq sigs r { w with Γ := Γstar } body with
  | .reject s why => .reject s why
  | .flows fb =>
      if worldsStacksEmpty fb.falls then
        match checkSeq sigs r
            { w with Γ := loopJoinEnv w.η Γstar fb.falls writes } rest with
        | .flows fr => .flows
            { exits := fb.exits || fr.exits
            , throws := fb.throws || fr.throws
            , falls := fr.falls
            , assumes := fb.assumes ++ fr.assumes }
        | res => res
      else .reject site "loop body is not stack-neutral"
termination_by (sfuel body + sfuel rest + 2, 0)

/-- The loop-invariant FIXED POINT: check the body at the current
    invariant, join the falls into it, and REPEAT until the join
    changes no binding — at which point every fall world is below the
    invariant by construction (the join dominates its operands), so
    the invariant is closed and the tail is checked there. The
    iteration terminates because each written variable's binding only
    ever gains GENERALIZED atoms (the anyValue-tag forms — finitely
    many per variable), so the increasing chain stabilizes; the fuel
    encodes exactly that headroom (variables × generic atoms), and
    its exhaustion means the invariant did not close — a conservative
    reject. -/
def checkLoopIter (sigs : SigTable) (r : Ty) (w : World)
    (writes : List «String») (body rest : List Instr)
    (site : Instr) (fuel : Nat) : TCResult :=
  match fuel with
  | 0 => .reject site "loop invariant did not stabilize"
  | fuel + 1 =>
      match checkSeq sigs r w body with
      | .reject s why => .reject s why
      | .flows fb =>
          if worldsStacksEmpty fb.falls then
            let Γ' := loopJoinEnv w.η w.Γ fb.falls writes
            if envStable Γ' w.Γ then
              match checkSeq sigs r { w with Γ := Γ' } rest with
              | .flows fr => .flows
                  { exits := fb.exits || fr.exits
                  , throws := fb.throws || fr.throws
                  , falls := fr.falls
                  , assumes := fb.assumes ++ fr.assumes }
              | res => res
            else
              checkLoopIter sigs r { w with Γ := Γ' } writes body rest site fuel
          else .reject site "loop body is not stack-neutral"
  termination_by (sfuel body + sfuel rest + 3, fuel)
  decreasing_by
    all_goals
      first
        | (apply Prod.Lex.left; omega)
        | (apply Prod.Lex.right <;> first | rfl | omega)

/-- The for-each over a CONCRETE list: the structural simulation.
    One kEval/kSet/body block per element — exactly the instruction
    sequence the machine runs — with each block's fall worlds feeding
    the next block. This IS the machine's execution, so the check and
    the semantics agree by construction. -/
def checkForList (sigs : SigTable) (r : Ty) (w : World) (x : «String»)
    (body rest : List Instr) : List JSValue → TCResult
  | [] => checkSeq sigs r w rest
  | v :: vs' =>
      match checkSeq sigs r w (.kEval (.const v) :: .kSet x :: body) with
      | .reject s why => .reject s why
      | .flows fb =>
          fb.falls.foldl (fun acc u =>
            mergeTC acc (checkForList sigs r u x body rest vs')) noFlows
  termination_by elems => (sfuel body + sfuel rest + 3, elems.length + 1)
  decreasing_by
    all_goals
      first
        | (apply Prod.Lex.left; omega)
        | (apply Prod.Lex.right <;> first | rfl | (simp only [List.length_cons]; omega))
        | exact lex_pair_left_of_le
            (by simp only [sfuel_cons, ifuel, efuel]; omega) (by omega)
end

def forAtomTC (sigs : SigTable) (r : Ty) (w : World) (x : «String»)
    (body rest : List Instr) : VTy → TCResult
  | .isValue (.listV []) => checkSeq sigs r { w with σ := [] } rest
  | .isValue (.listV _) | .anyValue .list =>
      mergeTC (checkSeq sigs r { w with σ := [] } rest)
        (checkLoopBody (checkSeq sigs r
            { w with σ := [], Γ := (x, anyT) :: w.Γ } body)
          (.kForStart x body) []
          (fun wsf => wsf.foldl (fun acc u =>
             mergeTC acc (checkSeq sigs r u rest)) noFlows))
  | _ => .reject (.kForStart x body) "for-each over a non-list"
termination_by sfuel body + sfuel rest + 1
decreasing_by
  all_goals
    first
      | (simp only [sfuel_cons, ifuel, efuel]; omega)
      | (simp only [sfuel_cons]; omega)
      | omega


def typecheckSeq (sigs : SigTable) (r : Ty) (Γ : TyEnv) (seq : List Instr) : TCResult :=
  checkSeq sigs r { Γ := Γ, σ := [] } seq

def typecheckAO (sigs : SigTable)
    (name : «String») (params : List «String») (body : List Instr) : Option TCResult :=
  match sigFind sigs name with
  | none =>
      some (.reject (body.head?.getD .kRet)
        (name ++ " has no entry in the signature table"))
  | some (paramTys, retj) =>
      if params.length != paramTys.length then
        some (.reject (body.head?.getD .kRet)
          (name ++ ": registry arity/signature arity mismatch"))
      else match typecheckSeq sigs (complTy retj) (zipTy params paramTys) body with
        | .flows f =>
            -- JUDGEMENT CONSISTENCY: a body that can exit via a throw
            -- must carry throw in its declared completion judgement
            if partialTerminal f && (!f.throws || complCanThrow retj) then none
            else some (.flows f)
        | res => some res

def typecheckReg (sigs : SigTable) (reg : AOReg) : Option («String» × TCResult) :=
  match reg with
  | [] => none
  | (name, (params, prog)) :: rest =>
      match typecheckAO sigs name params (compileSteps prog) with
      | some r => some (name, r)
      | none => typecheckReg sigs rest

def typecheckRegOk (sigs : SigTable) (reg : AOReg) : Bool :=
  (typecheckReg sigs reg).isNone