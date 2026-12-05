import Mathlib.CategoryTheory.Functor.Category

/-!
# Kernel-cheap conversion proofs by explicit congruence

Two tactics that replace a conversion `x ≡ y` the kernel would check by unfolding (often far
beyond what is needed when `x` and `y` are large terms built from derived functors) by an
explicit congruence proof, whose kernel check compares only matching arguments.

* `assoc_kernel_congr` closes `a ≫ b ≫ r = t` when `(a ≫ b) ≫ r` and `t` are definitionally
  equal, by congruence along compositions and through the wrapper `natApp` at components of
  natural transformations.
* `hkapply e using h₁, …, hₙ` applies the lemma `e` whose last `n` hypotheses are filled by
  `h₁, …, hₙ`. The variables of `e` are assigned syntactically from the goal and the
  hypotheses, and the types of the hypotheses and of the conclusion are converted to the
  instantiated premises and the goal by heterogeneous congruence (`HEq`), which unfolds
  definitions only where the head constants of the two sides differ.

Both tactics only build proof terms; every conversion is checked by the kernel when the
declaration using the tactic is added to the environment.
-/

namespace Langlands.Tactic.KernelCongr

open CategoryTheory

/-- The component of a natural transformation at an object, as a regular definition. The kernel
compares the arguments of two applications of `natApp` before unfolding it, whereas it may unfold
the projection `NatTrans.app` together with its structure argument. -/
def natApp {C : Type*} [Category C] {D : Type*} [Category D] {F G : C ⥤ D} (α : F ⟶ G) (X : C) :
    F.obj X ⟶ G.obj X :=
  α.app X

/-- Congruence of composition. -/
theorem comp_congr {C : Type*} [Category C] {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : f ≫ g = f' ≫ g' := by
  rw [hf, hg]

open Lean Meta

/-- A proof of `x = y` by congruence along compositions, through `natApp` at components of natural
transformations, and by `rfl` elsewhere. -/
partial def mkKernelCongr (x y : Expr) : MetaM Expr := do
  let ty ← mkEq x y
  if x == y then return ← mkEqRefl x
  if x.isAppOfArity ``CategoryStruct.comp 7 && y.isAppOfArity ``CategoryStruct.comp 7 then
    let hf ← mkKernelCongr x.getAppArgs[5]! y.getAppArgs[5]!
    let hg ← mkKernelCongr x.getAppArgs[6]! y.getAppArgs[6]!
    let pf ← mkAppM ``Langlands.Tactic.KernelCongr.comp_congr #[hf, hg]
    return ← mkExpectedTypeHint pf ty
  if x.isAppOfArity ``NatTrans.app 8 && y.isAppOfArity ``NatTrans.app 8 then
    let nx ← mkAppOptM ``Langlands.Tactic.KernelCongr.natApp (x.getAppArgs.map some)
    let ny ← mkAppOptM ``Langlands.Tactic.KernelCongr.natApp (y.getAppArgs.map some)
    let h₁ ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x nx)
    let h₂ ← mkExpectedTypeHint (← mkEqRefl nx) (← mkEq nx ny)
    let h₃ ← mkExpectedTypeHint (← mkEqRefl y) (← mkEq y ny)
    let pf ← mkEqTrans h₁ (← mkEqTrans h₂ (← mkEqSymm h₃))
    return ← mkExpectedTypeHint pf ty
  mkExpectedTypeHint (← mkEqRefl x) ty

open Lean.Elab.Tactic in
/-- Close a goal `a ≫ b ≫ r = t` by reassociating the left side to `(a ≫ b) ≫ r` and comparing
the result with `t` by `mkKernelCongr`. -/
elab "assoc_kernel_congr" : tactic => do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "assoc_kernel_congr: not an equation"
  unless lhs.isAppOfArity ``CategoryStruct.comp 7 do
    throwError "assoc_kernel_congr: the left side is not a composite"
  let args := lhs.getAppArgs
  let r₁ := args[6]!
  unless r₁.isAppOfArity ``CategoryStruct.comp 7 do
    throwError "assoc_kernel_congr: the left side is not of the form a ≫ b ≫ r"
  let a₁ := r₁.getAppArgs
  let catInst := args[1]!.appArg!
  let pf ← mkAppOptM ``Category.assoc #[some args[0]!, some catInst, some args[2]!, some args[3]!,
    some a₁[3]!, some args[4]!, some args[5]!, some a₁[5]!, some a₁[6]!]
  let h₀ ← mkEqSymm pf
  let some (_, _, lhs') := (← inferType h₀).eq? | throwError "assoc_kernel_congr: associativity"
  let h₁ ← mkKernelCongr lhs' rhs
  g.assign (← mkExpectedTypeHint (← mkEqTrans h₀ h₁) tgt)

/-- One step of head reduction: the projection of a structure instance (computed by `whnf` of the
structure argument), or the unfolding of a definition. -/
def unfoldStep? (e : Expr) : MetaM (Option Expr) := do
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  if let some info ← getProjectionFnInfo? c then
    if h : info.numParams < args.size then
      let s ← whnf args[info.numParams]
      let .const ctor _ := s.getAppFn | return none
      if ctor != info.ctorName then return none
      let some fld := s.getAppArgs[info.numParams + info.i]? | return none
      return some (mkAppN fld (args.extract (info.numParams + 1) args.size)).headBeta
    return none
  let .defnInfo _ ← getConstInfo c | return none
  let some e' ← delta? e | return none
  return some e'.headBeta

/-- Head reductions of `e` by `unfoldStep?` until its head is `target`, at most `n` steps. -/
def reachHead (target : Name) (e : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n + 1 => do
    let some e' ← unfoldStep? e | return none
    if e'.getAppFn.isConstOf target then return some e'
    reachHead target e' n

/-- The head constant of the structure argument of a projection-function application. -/
def projStructHead? (e : Expr) : MetaM (Option Name) := do
  let .const c _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? c | return none
  let some s := e.getAppArgs[info.numParams]? | return none
  return s.getAppFn.constName?

/-- `HEq x y` by `rfl`, typed with the inferred types of `x` and `y`. -/
def rflHEq (x y : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkHEqRefl x) (← mkHEq x y)

/-- `HEq.trans` of three proofs. -/
def heqTrans3 (h₁ h₂ h₃ : Expr) : MetaM Expr := do
  mkHEqTrans h₁ (← mkHEqTrans h₂ h₃)

/-- A proof of `HEq x y`, typed with the inferred types of `x` and `y`, for definitionally equal
`x` and `y`. At applications of the same constant to the same number of arguments it uses the
`hcongr` lemma of the constant, never converting the heterogeneous equations of the arguments to
equations, so that the kernel only compares types that already occur in typing `x` and `y`. At
projections of structures with different heads, and at applications of different constants, it
reduces the heads explicitly (`unfoldStep?`, `reachHead`). Elsewhere it uses `rfl`. Proofs are
compared by proof irrelevance. Results are memoized in `cache`; `fuel` bounds the depth. -/
partial def kH (cache : IO.Ref (Std.HashMap (Expr × Expr) Expr)) (fuel : Nat) (x y : Expr) :
    MetaM Expr := do
  if x == y then return ← mkHEqRefl x
  if let some p := (← cache.get).get? (x, y) then return p
  let p ← go
  cache.modify (·.insert (x, y) p)
  return p
where
  go : MetaM Expr := do
    let x' := x.consumeMData.headBeta
    let y' := y.consumeMData.headBeta
    if x' != x || y' != y then
      return ← heqTrans3 (← rflHEq x x') (← kH cache fuel x' y') (← mkHEqSymm (← rflHEq y y'))
    if (← isProof x) then
      return mkApp4 (mkConst ``proof_irrel_heq) (← inferType x) (← inferType y) x y
    if x.isAppOfArity ``cast 4 then
      let a := x.getAppArgs
      let h := mkAppN (mkConst ``cast_heq x.getAppFn.constLevels!) a
      return ← mkHEqTrans h (← kH cache fuel a[3]! y)
    if y.isAppOfArity ``cast 4 then
      let a := y.getAppArgs
      let h := mkAppN (mkConst ``cast_heq y.getAppFn.constLevels!) a
      return ← mkHEqTrans (← kH cache fuel x a[3]!) (← mkHEqSymm h)
    if fuel == 0 then return ← rflHEq x y
    let .const cx lx := x.getAppFn | return ← rflHEq x y
    let .const cy _ := y.getAppFn | return ← rflHEq x y
    let n := x.getAppNumArgs
    if cx == cy && n == y.getAppNumArgs && 0 < n then
      if (← getProjectionFnInfo? cx).isSome then
        let sx ← projStructHead? x
        let sy ← projStructHead? y
        if sx != sy && sx != some ``cast && sy != some ``cast then
          match ← unfoldStep? x, ← unfoldStep? y with
          | some x', some y' =>
            return ← heqTrans3 (← rflHEq x x') (← kH cache (fuel - 1) x' y')
              (← mkHEqSymm (← rflHEq y y'))
          | some x', none =>
            return ← mkHEqTrans (← rflHEq x x') (← kH cache (fuel - 1) x' y)
          | none, some y' =>
            return ← mkHEqTrans (← kH cache (fuel - 1) x y') (← mkHEqSymm (← rflHEq y y'))
          | none, none => pure ()
      let some thm ← mkHCongrWithArityForConst? cx lx n | return ← rflHEq x y
      let xs := x.getAppArgs
      let ys := y.getAppArgs
      let mut args := #[]
      for i in [:n] do
        let a := xs[i]!
        let b := ys[i]!
        args := args.push a |>.push b
        match thm.argKinds[i]! with
        | .eq =>
          if a == b then
            args := args.push (← mkEqRefl a)
          else if (← isProof a) then
            args := args.push (mkApp3 (mkConst ``proof_irrel) (← inferType a) a b)
          else
            let h ← kH cache (fuel - 1) a b
            let τ ← inferType a
            args := args.push (mkApp4 (mkConst ``eq_of_heq [← getLevel τ]) τ a b h)
        | _ =>
          if a == b then
            args := args.push (← mkHEqRefl a)
          else if (← isProof a) then
            args := args.push (mkApp4 (mkConst ``proof_irrel_heq) (← inferType a) (← inferType b) a b)
          else
            args := args.push (← kH cache (fuel - 1) a b)
      return mkAppN thm.proof args
    if cx != cy then
      if let some x' ← reachHead cy x 6 then
        return ← mkHEqTrans (← rflHEq x x') (← kH cache (fuel - 1) x' y)
      if let some y' ← reachHead cx y 6 then
        return ← mkHEqTrans (← kH cache (fuel - 1) x y') (← mkHEqSymm (← rflHEq y y'))
    rflHEq x y

/-- A proof of `P = T` for definitionally equal types `P T : Sort v`, from the proof of
`HEq P T` by `kH`. -/
def sortEq (cache : IO.Ref (Std.HashMap (Expr × Expr) Expr)) (P T : Expr) : MetaM Expr := do
  let h ← kH cache 400 P T
  let v ← getLevel P
  return mkApp4 (mkConst ``eq_of_heq [mkLevelSucc v]) (mkSort v) P T h

/-- Syntactic assignment of the metavariables of the pattern `p` from the corresponding subterms
of `t`, along applications of the same constant, binders and sorts. -/
partial def passign (visited : IO.Ref (Std.HashSet (Expr × Expr))) (p t : Expr) : MetaM Unit := do
  if !p.hasMVar then return
  if (← visited.get).contains (p, t) then return
  visited.modify (·.insert (p, t))
  match p with
  | .mvar m =>
    unless (← m.isAssigned) || t.hasLooseBVars do m.assign t
  | .app .. =>
    if p.getAppNumArgs == t.getAppNumArgs then
      match p.getAppFn, t.getAppFn with
      | .const n ls, .const n' ls' =>
        if n == n' then
          for l in ls, l' in ls' do discard <| isLevelDefEq l l'
          for a in p.getAppArgs, b in t.getAppArgs do passign visited a b
      | _, _ => pure ()
  | .sort l => if let .sort l' := t then discard <| isLevelDefEq l l'
  | .forallE _ d b _ =>
    if let .forallE _ d' b' _ := t then passign visited d d'; passign visited b b'
  | .lam _ d b _ =>
    if let .lam _ d' b' _ := t then passign visited d d'; passign visited b b'
  | _ => pure ()

/-- `Eq.mp` with explicit arguments. -/
def eqMP (pf h : Expr) : MetaM Expr := do
  let some (_, α, β) := (← inferType pf).eq? | throwError "eqMP: not an equation"
  return mkApp4 (mkConst ``Eq.mp [← getLevel α]) α β pf h

open Lean.Elab Lean.Elab.Tactic in
/-- The implementation of `hkapply`. -/
def runHKApply (e : Syntax) (hs : Array Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lem ← elabTerm e none
    let hyps ← hs.mapM fun h => elabTerm h none
    let (ms, _, concl) ← forallMetaTelescope (← inferType lem)
    let k := hyps.size
    if ms.size < k then throwError "hkapply: the lemma has fewer than {k} hypotheses"
    let vars := ms.extract 0 (ms.size - k)
    let prem := ms.extract (ms.size - k) ms.size
    let visited ← IO.mkRef {}
    passign visited concl (← instantiateMVars (← g.getType))
    for m in prem, h in hyps do
      passign visited (← instantiateMVars (← inferType m)) (← instantiateMVars (← inferType h))
    for m in vars do
      unless (← m.mvarId!.isAssigned) do throwError "hkapply: unassigned variable {m}"
    let cache ← IO.mkRef {}
    for m in prem, h in hyps do
      let T ← instantiateMVars (← inferType m)
      let P ← instantiateMVars (← inferType h)
      m.mvarId!.assign (← eqMP (← sortEq cache P T) h)
    let Q ← instantiateMVars (← g.getType)
    let C ← instantiateMVars concl
    let app ← instantiateMVars (mkAppN lem ms)
    g.assign (← eqMP (← sortEq cache C Q) app)

open Lean.Elab.Tactic in
/-- `hkapply e using h₁, …, hₙ` closes the goal by the lemma `e`, whose last `n` hypotheses are
filled by `h₁, …, hₙ`. The variables of `e` are assigned syntactically from the
goal and from the types of the hypotheses; the types of `h₁, …, hₙ` and the conclusion are then
converted to the instantiated premises and to the goal by the heterogeneous congruence `kH`. -/
elab "hkapply " e:term " using " hs:term,+ : tactic =>
  runHKApply e hs.getElems

open Lean.Elab Lean.Elab.Tactic in
/-- `kexact e` closes a goal `G` with a term `e : P`, for `P` definitionally equal to `G`, by
`Eq.mp` along the proof of `P = G` by the heterogeneous congruence `kH`. The goal may be a
proposition or a type. -/
elab "kexact " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let h ← elabTerm e none
    let P ← instantiateMVars (← inferType h)
    let G ← instantiateMVars (← g.getType)
    let cache ← IO.mkRef {}
    g.assign (← eqMP (← sortEq cache P G) h)

end Langlands.Tactic.KernelCongr
