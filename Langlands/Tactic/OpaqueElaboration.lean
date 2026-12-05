import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Closure
import Lean.Meta.Tactic.Delta
import Lean.Meta.Transform
import Lean.Util.ForEachExprWhere

/-!
# Elaborating a proof with selected constants as parameters

`exact_opaque_unfolding [a₁, …] [c₁, …] e` closes the goal by elaborating `e` in a context
where the constants `cᵢ` are free variables. First the definitions `aⱼ` are unfolded in the goal
and in the types of the local hypotheses, and local definitions are replaced by their values. Every
constant whose type, with the `aⱼ` unfolded, mentions a constant made into a variable becomes a
variable as well. The elaborator checks `e` against the resulting goal without unfolding any
of these constants. The proof is closed into an auxiliary theorem over the new variables, which
the kernel checks, and this theorem is applied to the original constants and hypotheses.
-/

namespace Langlands.Tactic.OpaqueElaboration

open Lean Meta Elab Tactic

/-- Replace `let` expressions, local definitions and metadata by their contents, after
instantiating assigned metavariables. -/
def inlineLets (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun e => do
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

/-- Whether the constant `n` is one of `names`, or a private declaration whose name without the
private prefix is one of `names`. -/
def matchesName (names : Array Name) (n : Name) : Bool :=
  names.contains n || (privateToUserName? n).any names.contains

/-- Unfold the definitions named in `aliases` and replace local definitions by their values. -/
def expand (aliases : Array Name) (e : Expr) : MetaM Expr := do
  let e ← inlineLets e
  inlineLets (← deltaExpand e (matchesName aliases))

/-- The distinct constants, with their universe levels, occurring in `e`. -/
def constantsIn (e : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  e.forEachWhere Expr.isConst fun c => r.modify fun cs => if cs.contains c then cs else cs.push c
  r.get

/-- The type of a constant occurrence `c.{us}`, with the aliases unfolded. -/
def constantType (aliases : Array Name) (c : Expr) : MetaM Expr := do
  let info ← getConstInfo c.constName!
  expand aliases (info.instantiateTypeLevelParams c.constLevels!)

/-- Select the constant occurrences to be made into variables, starting from those in `roots`:
the occurrences of the named constants, and, repeatedly, every occurrence whose type mentions a
selected occurrence. The result lists each selected occurrence after those in its type. -/
def selectConstants (aliases constants : Array Name) (roots : Array Expr) :
    MetaM (Array (Expr × Expr)) := do
  let mut seen : Std.HashMap Expr Expr := {}
  let mut order : Array Expr := #[]
  let mut queue : Array Expr := #[]
  for root in roots do
    for c in ← constantsIn root do
      unless queue.contains c do queue := queue.push c
  let mut selected : Std.HashSet Expr := {}
  let mut changed := true
  while changed do
    changed := false
    let mut i := 0
    while i < queue.size do
      let c := queue[i]!
      i := i + 1
      if selected.contains c then continue
      let ty ← match seen[c]? with
        | some ty => pure ty
        | none => constantType aliases c
      seen := seen.insert c ty
      let tyConsts ← constantsIn ty
      if matchesName constants c.constName! || tyConsts.any selected.contains then
        selected := selected.insert c
        order := order.push c
        changed := true
        for d in tyConsts do
          unless queue.contains d do queue := queue.push d
  -- Sort topologically: each selected constant after the selected constants in its type.
  let mut sorted : Array Expr := #[]
  let mut done : Std.HashSet Expr := {}
  for c in order do
    let mut stack : Array (Expr × Bool) := #[(c, false)]
    while stack.size > 0 do
      let (d, expanded) := stack.back!
      stack := stack.pop
      if done.contains d then continue
      if expanded then
        done := done.insert d
        sorted := sorted.push d
      else
        stack := stack.push (d, true)
        for e in ← constantsIn seen[d]! do
          if selected.contains e && !done.contains e then stack := stack.push (e, false)
  return sorted.map fun c => (c, seen[c]!)

/-- Introduce a variable for each entry, with its type rewritten by the earlier replacements. -/
partial def withReplacements {α : Type} (entries : List (Name × Expr × Expr))
    (repls : Std.HashMap Expr Expr) (vars : Array Expr)
    (k : Std.HashMap Expr Expr → Array Expr → TacticM α) : TacticM α := do
  match entries with
  | [] => k repls vars
  | (name, original, type) :: rest =>
    let type := type.replace fun e => repls[e]?
    withLocalDeclD name type fun x =>
      withReplacements rest (repls.insert original x) (vars.push x) k

/-- Close the main goal by elaborating `stx` with the definitions `aliases` unfolded and the
constants `constants`, together with every constant whose type mentions them, as variables. -/
def exactOpaque (aliases constants : Array Name) (stx : Syntax) : TacticM Unit :=
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let target' ← expand aliases target
    let locals := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d
    let localTypes ← locals.mapM fun d => expand aliases d.type
    let selected ← selectConstants aliases constants (#[target'] ++ localTypes)
    let entries : List (Name × Expr × Expr) :=
      (selected.map fun (c, ty) => (c.constName!.eraseMacroScopes, c, ty)).toList ++
      ((locals.zip localTypes).map fun (d, ty) => (d.userName, d.toExpr, ty)).toList
    let oldFVars := locals.map (·.toExpr)
    let aux ← withReplacements entries {} #[] fun repls vars => do
      let newFVars := oldFVars.map fun x => repls[x]!
      let goal' := target'.replace fun e => repls[e]?
      let proof ← Tactic.elabTermEnsuringType stx goal'
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      if proof.hasExprMVar then
        throwError "exact_opaque_unfolding: the proof has unassigned metavariables\
          {indentExpr proof}"
      let proof := proof.replaceFVars oldFVars newFVars
      let type ← mkForallFVars vars goal'
      let value ← mkLambdaFVars vars (mkExpectedPropHint proof goal')
      mkAuxTheorem type value (zetaDelta := true)
    let args := selected.map (·.1) ++ oldFVars
    goal.assign (mkExpectedPropHint (mkExpectedPropHint (mkAppN aux args) target') target)
    replaceMainGoal []

/-- Resolve a constant name, keeping an unresolved name as written: a private declaration of
another module is matched by its name without the private prefix. -/
def resolveName (id : Syntax) : TacticM Name := do
  try realizeGlobalConstNoOverloadWithInfo id
  catch _ => return id.getId

/-- `exact_opaque_unfolding [a₁, …] [c₁, …] e` unfolds the definitions `aⱼ` in the goal and the
local hypotheses, makes the constants `cᵢ` and every constant whose type mentions them into
variables, elaborates `e` against the resulting goal and closes the original goal with the
kernel-checked auxiliary theorem. -/
syntax (name := exactOpaqueTactic)
  "exact_opaque_unfolding " "[" ident,* "]" "[" ident,* "]" term : tactic

@[tactic exactOpaqueTactic]
def evalExactOpaque : Tactic := fun stx => do
  match stx with
  | `(tactic| exact_opaque_unfolding [$aliases,*] [$constants,*] $e) =>
    let aliases ← aliases.getElems.mapM resolveName
    let constants ← constants.getElems.mapM resolveName
    exactOpaque aliases constants e
  | _ => throwUnsupportedSyntax

end Langlands.Tactic.OpaqueElaboration
