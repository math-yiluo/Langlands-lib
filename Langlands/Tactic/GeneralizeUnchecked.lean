import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Transform

/-!
# Generalizing a subterm of a large goal

`generalize_unchecked x := e` replaces the main goal `G[e]` by `∀ x, G[x]`, where `G[x]` is `G`
with the matches of `e` described below replaced by the variable `x`. The tactic does not
introduce `x`, and it closes the old goal with the application `m e` of the metavariable `m` of
the new goal.

It differs from Lean's `generalize e = x` in three ways, each of which matters for goals that are
large expressions with much sharing, such as equations of morphisms between derived functors.

* The tactic replaces the matching expressions visited by `Lean.Meta.transform`. This traversal
  descends to the head and the arguments of an application, skipping its intermediate
  application prefixes: in `f a b` it visits `f`, `a` and `b`, but not `f a`. It also descends
  into the domains and bodies of binders and `let`s, `let` values and projected structures, and
  it stops at a match. It caches its results by structural equality, so it processes each
  structurally distinct visited expression once. The search of `generalize`
  (`Lean.Meta.kabstract`) descends into both children of every application, so it also finds
  application prefixes, but it visits the goal as a tree without a cache: its cost grows with the
  unshared size of the goal, which can be exponentially larger than the goal itself. An
  occurrence of `e` in the goal that is only an intermediate application prefix is not replaced,
  and the tactic fails when no visited expression matches.
* A visited expression matches `e` when it is syntactically equal to `e`, or when its head
  symbol and number of arguments are those of `e` and it is definitionally equal to `e` at
  instances transparency.
* The abstracted goal `∀ x, G[x]` is not type-checked by the elaborator. `generalize` checks it,
  and that check can meet the same unfoldings of derived functors and comparison isomorphisms as
  a direct conversion. The kernel checks the final proof term, so a goal `∀ x, G[x]` that is not
  type-correct makes the declaration fail in the kernel.

Since the new goal keeps `x` bound, a proof `p : ∀ x, G[x]` given for it, for instance as
`exact id (fun x => ...)`, stays in the final term as `id p e`: the kernel checks `p` with `x`
free, where the expensive subterm `e` is an opaque variable, and the application `id p e` has
the type `G[e]` of the old goal up to the matches found at instances transparency.
(`instantiateMVars` would β-reduce a bare `(fun x => q) e` and so reinsert `e` into `q`; the
`id` prevents this.)
-/

namespace Langlands.Tactic.GeneralizeUnchecked

open Lean Meta Elab Tactic

/-- `generalize_unchecked x := e` replaces the main goal `G[e]` by `∀ x, G[x]`, abstracting the
matching expressions visited by `Lean.Meta.transform`. The traversal descends to the head and the
arguments of an application, skipping intermediate application prefixes, and processes each
structurally distinct visited expression once. A visited expression matches `e` when it is
syntactically equal to `e`, or when it has the head symbol and number of arguments of `e` and is
definitionally equal to `e` at instances transparency. The tactic fails when no visited
expression matches. The abstracted goal is not type-checked by the elaborator; the kernel checks
the resulting proof term. -/
elab "generalize_unchecked " x:ident " := " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let e ← Term.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let tgt ← instantiateMVars (← g.getType)
    let ty ← inferType e
    let found ← IO.mkRef false
    let body ← withLocalDeclD x.getId ty fun v => do
      let r ← Meta.transform tgt (pre := fun s => do
        if s.toHeadIndex == e.toHeadIndex && s.headNumArgs == e.headNumArgs then
          if s == e then
            found.set true
            return .done v
          if ← withTransparency .instances (isDefEq s e) then
            found.set true
            return .done v
        return .continue)
      mkForallFVars #[v] r
    unless ← found.get do throwError "generalize_unchecked: no occurrence of the term found"
    let m ← mkFreshExprSyntheticOpaqueMVar body (← g.getTag)
    g.assign (mkApp m e)
    replaceMainGoal [m.mvarId!]

end Langlands.Tactic.GeneralizeUnchecked
