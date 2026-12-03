import Lean.Meta.AppBuilder
import Lean.Meta.Closure
import Lean.Meta.CollectMVars
import Lean.Meta.Transform
import Lean.Util.CollectFVars
import Lean.Util.FindExpr

namespace Langlands.Tactic

open Lean Meta

private def inlineLets (e : Expr) : MetaM Expr :=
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

/-- Fail with the list of metavariables if `e` still depends on unassigned metavariables, whose
local contexts would otherwise not be abstracted. -/
private def ensureNoMVars (what : String) (e : Expr) : MetaM Unit := do
  if e.hasExprMVar then
    throwError "{what} has unassigned metavariables {(← getMVars e).map mkMVar}"

/-- Find monomorphic occurrences of the selected constants. List the dependencies of a constant
before that constant, so its type can also be expressed using the preceding parameters. -/
private def getConstants (names : Array Name) (types : Array Expr) : MetaM (Array Expr) := do
  let mut types := types
  let mut found : Array Expr := #[]
  for name in names.reverse do
    for ty in types do
      for _ in [:50] do
        let some e := ty.find? (fun e => e.isConstOf name && !found.contains e) | break
        found := found.push e
        types := types.push (← inferType e)
  return found.reverse

private def getLocals (types : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut fvars := types.foldl Lean.collectFVars {}
  let mut decls := #[]
  for d in (← getLCtx).getFVars.reverse do
    if fvars.fvarSet.contains d.fvarId! then
      let ty ← inlineLets (← instantiateMVars (← d.fvarId!.getType))
      decls := decls.push (d, ty)
      fvars := Lean.collectFVars fvars ty
  return decls.reverse

private partial def withAbstractArguments (args : List (Expr × Expr))
    (repls : Std.HashMap Expr Expr) (fvars : Array Expr)
    (body : Std.HashMap Expr Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  match args with
  | [] => body repls fvars
  | (x, t) :: rest =>
    let t := t.replace fun e => repls[e]?
    let name ← if x.isConst then pure x.constName! else x.fvarId!.getUserName
    withLocalDeclD name t fun x' =>
      withAbstractArguments rest (repls.insert x x') (fvars.push x') body

private def abstractArguments (constants : Array Name)
    (roots : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let locals ← getLocals roots
  let selected ← getConstants constants (roots ++ locals.map Prod.snd)
  let decls ← selected.mapM fun e => do return (e, ← inferType e)
  return decls ++ locals

/-- Transfer a proof between two definitionally equal propositions. The auxiliary theorem checks
conversion with the specified constants as parameters, preventing expensive unfolding of those
constants underneath applications of structure projections. -/
def castWithOpaque (constants : Array Name) (proof target : Expr) : MetaM Expr := do
  let proof ← inlineLets (← instantiateMVars proof)
  let source ← inlineLets (← instantiateMVars (← inferType proof))
  let target' ← inlineLets (← instantiateMVars target)
  ensureNoMVars "the proof" proof
  ensureNoMVars "the target" target'
  if source == target' then return mkExpectedPropHint proof target'
  let args ← abstractArguments constants #[source, target']
  let conversion ← withAbstractArguments args.toList {} #[] fun repls vars => do
    let source := source.replace fun e => repls[e]?
    let target := target'.replace fun e => repls[e]?
    let type ← mkForallFVars vars (.forallE `h source target .default)
    let value ← mkLambdaFVars vars (.lam `h source (mkExpectedPropHint (.bvar 0) target) .default)
    mkAuxTheorem type value (zetaDelta := true)
  return mkExpectedPropHint (mkApp (mkAppN conversion (args.map Prod.fst)) proof) target'

/-- Check a proof application with the specified constants as parameters, then instantiate the
auxiliary theorem with their actual values. -/
def applyWithOpaque (constants : Array Name) (proof target : Expr) : MetaM Expr := do
  let proof ← inlineLets (← instantiateMVars proof)
  let target' ← inlineLets (← instantiateMVars target)
  ensureNoMVars "the proof" proof
  ensureNoMVars "the target" target'
  let args ← abstractArguments constants #[proof, target']
  let proof' ← withAbstractArguments args.toList {} #[] fun repls vars => do
    let proof := proof.replace fun e => repls[e]?
    let target := target'.replace fun e => repls[e]?
    let type ← mkForallFVars vars target
    let value ← mkLambdaFVars vars (mkExpectedPropHint proof target)
    mkAuxTheorem type value (zetaDelta := true)
  return mkExpectedPropHint (mkAppN proof' (args.map Prod.fst)) target'

/-- Replace every local definition in `e`, both a `let` expression and a free variable with a
value, by its value, after instantiating assigned metavariables. A proof term processed in this
way contains no comparison between a local definition and its value, so that the kernel does not
need to unfold either of them underneath a projection. -/
def inlineLocalDefinitions (e : Expr) : MetaM Expr := do
  let e ← inlineLets (← instantiateMVars e)
  ensureNoMVars "the expression" e
  return e

end Langlands.Tactic
