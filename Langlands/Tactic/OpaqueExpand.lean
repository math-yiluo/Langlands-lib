import Lean

/-!
# Conversions checked with derived functors abstracted

Two elaborators for proofs whose statements contain derived functors: the tactic
`opaque_cast [c₁, …] h`, which closes a goal with a term `h` of a definitionally equal type, and
the term `opaque_app% [c₁, …] e`, which elaborates a proof `e` on its own. In both, the kernel
checks the conversion (or the proof) in an auxiliary theorem in which the derived functors
`Functor.leftDerivedFunctor`, the comparison isomorphisms `leftDerivedUpperStarComp`,
`leftDerivedUpperStarCompOfEq`, `pullbackSquareComparison`, and every constant whose type mentions
one of them, are parameters. The kernel then cannot unfold their constructions.

They follow `Langlands.Tactic.castWithOpaque` and `Langlands.Tactic.applyWithOpaque`
(`Langlands.Tactic.AbstractDefinitionalEquality`) with two differences:
- The constants `cᵢ` are unfolded first, in the two types, in the types of the free variables
  and in the types of the abstracted constants. This applies to abbreviations that hide a derived
  functor, such as `pointStalkComplex`.
- The abstracted constants are selected automatically, from the base list above, by closing it
  under "the expanded type mentions a selected constant".
-/

namespace Langlands.Tactic

open Lean Meta in
/-- Replace every local definition in `e` by its value. -/
def inlineLetsAux (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match e with
    | .fvar x =>
      if let some v := (← x.getDecl).value? then return .visit (← instantiateMVars v)
      return .continue
    | .mvar _ =>
      let e' ← instantiateMVars e
      return if e == e' then .continue else .visit e'
    | .letE _ _ value body _ => return .visit (body.instantiate1 value)
    | .mdata _ inner => return .visit inner
    | _ => return .continue)

open Lean Meta in
/-- Inline local definitions, then unfold the constants `names` and beta-reduce. -/
def expandNamed (names : Array Name) (e : Expr) : MetaM Expr := do
  let e ← inlineLetsAux (← instantiateMVars e)
  Core.betaReduce (← deltaExpand e (names.contains ·))

open Lean Meta in
/-- The constants of the expressions and of the types of their free variables, after expansion. -/
def opaqueCandidates (expand : Expr → MetaM Expr) (exprs : Array Expr) : MetaM NameSet := do
  let mut fv : CollectFVars.State := {}
  for e in exprs do fv := collectFVars fv e
  let mut todo := fv.fvarIds.toList
  let mut seenF : FVarIdSet := {}
  let mut cands : NameSet := {}
  for e in exprs do
    for c in e.getUsedConstants do cands := cands.insert c
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if seenF.contains x then continue
    seenF := seenF.insert x
    if (← x.getDecl).value?.isSome then continue
    let ty ← expand (← x.getType)
    for c in ty.getUsedConstants do cands := cands.insert c
    todo := todo ++ (collectFVars {} ty).fvarIds.toList
  return cands

open Lean Meta in
/-- Close `base` under "the expanded type mentions a selected constant", over the candidates, and
order the selection so that every constant comes after the selected constants of its type. -/
def opaqueSelection (base : Array Name) (expand : Expr → MetaM Expr) (exprs : Array Expr)
    (exclude : Array Name) : MetaM (Array Name) := do
  let mut cands ← opaqueCandidates expand exprs
  let mut tyConsts : Std.HashMap Name (Array Name) := {}
  for b in base do
    for c in (← expand (← getConstInfo b).type).getUsedConstants do cands := cands.insert c
  let mut sel : NameSet := base.foldl (·.insert ·) {}
  let mut changed := true
  while changed do
    changed := false
    for c in cands.toList do
      if sel.contains c || exclude.contains c then continue
      let some ci := (← getEnv).find? c | continue
      let used ← match tyConsts[c]? with
        | some u => pure u
        | none => do
          let u := (← expand ci.type).getUsedConstants
          tyConsts := tyConsts.insert c u
          pure u
      if used.any sel.contains then
        sel := sel.insert c
        changed := true
        for d in used do cands := cands.insert d
  let mut order : Array Name := #[]
  let mut done : NameSet := {}
  let mut remaining := sel.toList
  while !remaining.isEmpty do
    let mut next := []
    let mut progress := false
    for c in remaining do
      let used := (← expand (← getConstInfo c).type).getUsedConstants
      if used.all (fun d => d == c || !sel.contains d || done.contains d) then
        order := order.push c
        done := done.insert c
        progress := true
      else
        next := c :: next
    if !progress then throwError "cyclic opaque selection {next}"
    remaining := next
  return order

open Lean Meta in
/-- The occurrences of the selected constants in `types`, each with its expanded type, listed so
that the constants of a type come before it. -/
def opaqueConstants (names : Array Name) (expand : Expr → MetaM Expr) (types : Array Expr) :
    MetaM (Array (Expr × Expr)) := do
  let mut types := types
  let mut found : Array (Expr × Expr) := #[]
  for name in names.reverse do
    for ty in types do
      for _ in [:50] do
        let some e := ty.find? (fun e => e.isConstOf name && !found.any (·.1 == e)) | break
        let t ← expand (← inferType e)
        found := found.push (e, t)
        types := types.push t
  return found.reverse

open Lean Meta in
/-- The free variables of `types`, with their expanded types, in context order. -/
def opaqueLocals (expand : Expr → MetaM Expr) (types : Array Expr) :
    MetaM (Array (Expr × Expr)) := do
  let mut fvars := types.foldl Lean.collectFVars {}
  let mut decls := #[]
  for d in (← getLCtx).getFVars.reverse do
    if fvars.fvarSet.contains d.fvarId! then
      let ty ← expand (← d.fvarId!.getType)
      decls := decls.push (d, ty)
      fvars := Lean.collectFVars fvars ty
  return decls.reverse

open Lean Meta in
/-- Introduce a parameter for each abstracted expression, with the earlier ones replaced in its
type. -/
partial def withOpaqueArguments (args : List (Expr × Expr)) (repls : Std.HashMap Expr Expr)
    (fvars : Array Expr) (body : Std.HashMap Expr Expr → Array Expr → MetaM Expr) :
    MetaM Expr := do
  match args with
  | [] => body repls fvars
  | (x, t) :: rest =>
    let t := t.replace fun e => repls[e]?
    let name ← if x.isConst then pure x.constName! else x.fvarId!.getUserName
    withLocalDeclD name t fun x' =>
      withOpaqueArguments rest (repls.insert x x') (fvars.push x') body

open Lean Meta in
/-- `Langlands.Tactic.castWithOpaque`, where the proposition, the target, the types of the
selected constants and the types of the free variables are first expanded by `expand`, so that
abbreviations hiding a selected constant are unfolded everywhere. -/
def castWithOpaqueExpand (constants : Array Name) (expand : Expr → MetaM Expr)
    (proof target : Expr) : MetaM Expr := do
  let proof ← inlineLetsAux (← instantiateMVars proof)
  let source ← expand (← inferType proof)
  let target' ← expand target
  if proof.hasExprMVar || source.hasExprMVar || target'.hasExprMVar then
    throwError "castWithOpaqueExpand: unassigned metavariables"
  let roots := #[source, target']
  let locals ← opaqueLocals expand roots
  let selected ← opaqueConstants constants expand (roots ++ locals.map Prod.snd)
  let args := selected ++ locals
  let conversion ← withOpaqueArguments args.toList {} #[] fun repls vars => do
    let source := source.replace fun e => repls[e]?
    let target := target'.replace fun e => repls[e]?
    let type ← mkForallFVars vars (.forallE `h source target .default)
    let value ← mkLambdaFVars vars (.lam `h source (mkExpectedPropHint (.bvar 0) target) .default)
    mkAuxTheorem type value (zetaDelta := true)
  return mkExpectedPropHint (mkApp (mkAppN conversion (args.map Prod.fst))
    (mkExpectedPropHint proof source)) target'

open Lean Meta in
/-- `Langlands.Tactic.applyWithOpaque` with expansion: the proof term `proof` of `target` is
checked by the kernel in an auxiliary theorem in which the selected constants are parameters. -/
def applyWithOpaqueExpand (constants : Array Name) (expand : Expr → MetaM Expr)
    (proof target : Expr) : MetaM Expr := do
  let proof ← expand proof
  let target ← expand target
  if proof.hasExprMVar || target.hasExprMVar then
    throwError "applyWithOpaqueExpand: unassigned metavariables"
  let roots := #[proof, target]
  let locals ← opaqueLocals expand roots
  let selected ← opaqueConstants constants expand (roots ++ locals.map Prod.snd)
  let args := selected ++ locals
  let proof' ← withOpaqueArguments args.toList {} #[] fun repls vars => do
    let proof := proof.replace fun e => repls[e]?
    let target := target.replace fun e => repls[e]?
    let type ← mkForallFVars vars target
    let value ← mkLambdaFVars vars (mkExpectedPropHint proof target)
    mkAuxTheorem type value (zetaDelta := true)
  return mkAppN proof' (args.map Prod.fst)

/-- The constants hiding the constructions of derived functors. -/
def opaqueBase : Array Lean.Name := #[`CategoryTheory.Functor.leftDerivedFunctor,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
  `AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison]

open Lean Meta Elab Term in
/-- `opaque_app% [c₁, …] e` elaborates the proof `e` and has the kernel check it in an auxiliary
theorem in which the derived functors and the constants whose types mention them are parameters,
after unfolding the constants `cᵢ`. -/
elab "opaque_app% " "[" us:ident,* "] " e:term : term => do
  let unfoldNames ← us.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let e ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let expand := expandNamed unfoldNames
  let e' ← expand e
  let ty' ← expand ty
  let sel ← opaqueSelection opaqueBase expand #[e', ty'] unfoldNames
  let proof ← applyWithOpaqueExpand sel expand e' ty'
  return mkExpectedPropHint proof (← inlineLetsAux ty)

open Lean Meta Elab Tactic in
/-- `opaque_cast [c₁, …] h` closes the goal with `h`, of a definitionally equal type. The
constants `cᵢ` are first unfolded in both types, in the types of the free variables and in the
types of the abstracted constants; the conversion is then checked by the kernel with the derived
functors, their comparison isomorphisms and every constant whose type mentions them as
parameters. -/
elab "opaque_cast " "[" us:ident,* "] " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let unfoldNames ← us.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let h ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  let expand := expandNamed unfoldNames
  let source ← expand (← inferType h)
  let gt ← instantiateMVars (← g.getType)
  let target ← expand gt
  let sel ← opaqueSelection opaqueBase expand #[source, target, h] unfoldNames
  let proof ← castWithOpaqueExpand sel expand h target
  g.assign (mkExpectedPropHint proof (← inlineLetsAux gt))
  replaceMainGoal []

end Langlands.Tactic
