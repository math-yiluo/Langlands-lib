import Mathlib.CategoryTheory.Functor.Basic

/-!
# The tactic `unfold_functor_obj`

`unfold_functor_obj at h₁ … hₙ ⊢` evaluates the objects and morphisms of functors built from
composition, identity functors, whiskering, currying of the tensor product and flipping: it
replaces `(F ⋙ G).obj X` by `G.obj (F.obj X)`, `(𝟭 C).obj X` by `X`,
`((curriedTensor C).obj X).obj Y` by `X ⊗ Y`,
`(((((Functor.whiskeringLeft₂ E).obj F₁).obj F₂).obj H).obj X).obj Y` by
`(H.obj (F₁.obj X)).obj (F₂.obj Y)`, and similarly for `Functor.map`, in the given hypotheses
and the goal, including partially applied functors such as the implicit functor arguments of
`NatTrans.app`, which no lemma used by `dsimp only [Functor.comp_obj, …]` matches.

The functors treated are applications of `Functor.comp`, `Functor.id`, `Functor.flip`,
`Functor.whiskeringLeft`, `Functor.whiskeringRight`, `Functor.whiskeringLeft₂`,
`Functor.postcompose₂` and `MonoidalCategory.curriedTensor`, and functors given by
`Functor.mk`. Such a functor is unfolded to a `Functor.mk` and the field `obj` or `map` is
selected and applied. The new types are definitionally equal to the old ones, and the
replacement is checked by the kernel.
-/

namespace Langlands.Tactic.FunctorObjUnfold

open Lean Meta Elab Tactic

/-- The functor constants whose objects and morphisms `unfold_functor_obj` evaluates. -/
def unfoldable : List Name :=
  [``CategoryTheory.Functor.comp, ``CategoryTheory.Functor.id, `CategoryTheory.Functor.flip,
    `CategoryTheory.Functor.whiskeringLeft, `CategoryTheory.Functor.whiskeringRight,
    `CategoryTheory.Functor.whiskeringLeft₂, `CategoryTheory.Functor.postcompose₂,
    `CategoryTheory.MonoidalCategory.curriedTensor]

/-- Unfolds a functor that is an application of a constant in `unfoldable` to a `Functor.mk`,
in at most `n` delta steps. -/
def toMk? (F : Expr) : Nat → CoreM (Option Expr)
  | 0 => return none
  | n + 1 => do
    if F.isAppOfArity ``CategoryTheory.Functor.mk 8 then return some F
    let some c := F.getAppFn.constName? | return none
    unless unfoldable.contains c do return none
    let some F' ← delta? F | return none
    toMk? F'.headBeta n

/-- For `e = F.obj X` or `e = F.map f` with `F` unfolding to a `Functor.mk`, the field `obj`
or `map` of that `Functor.mk` applied to `X` or to `f`. -/
def unfoldObjApp? (e : Expr) : CoreM (Option Expr) := do
  let idx? : Option Nat :=
    if e.isAppOfArity ``CategoryTheory.Functor.obj 6 then some 4
    else if e.isAppOfArity ``CategoryTheory.Functor.map 8 then some 5
    else none
  let some idx := idx? | return none
  let args := e.getAppArgs
  let some F' ← toMk? args[4]! 8 | return none
  return some ((F'.getArg! idx).beta (args.extract 5 args.size))

/-- Replaces all applications of `Functor.obj` and `Functor.map` to the functors treated by
`unfoldObjApp?` in `e`. -/
def unfoldObjApps (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun t => do
    match ← unfoldObjApp? t with
    | some t' => return .visit t'
    | none => return .done t)

/-- `unfold_functor_obj at h₁ … hₙ ⊢` evaluates the objects and morphisms of composites,
identity functors, whiskerings, curried tensor products and flips everywhere in the given
hypotheses and the goal, including partially applied functors such as the implicit functor
arguments of `NatTrans.app`. The new types are definitionally
equal to the old ones, and the replacement is checked by the kernel. -/
elab "unfold_functor_obj" loc:(Lean.Parser.Tactic.location)? : tactic => do
  withLocation (expandOptLocation (mkOptionalNode loc))
    (atLocal := fun fvarId => do
      let g ← getMainGoal
      let ty ← instantiateMVars (← fvarId.getType)
      let ty' ← unfoldObjApps ty
      unless ty' == ty do
        replaceMainGoal [← g.replaceLocalDeclDefEq fvarId ty'])
    (atTarget := do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.getType)
      let ty' ← unfoldObjApps ty
      unless ty' == ty do
        replaceMainGoal [← g.replaceTargetDefEq ty'])
    (failed := fun _ => throwError "unfold_functor_obj failed")

end Langlands.Tactic.FunctorObjUnfold
