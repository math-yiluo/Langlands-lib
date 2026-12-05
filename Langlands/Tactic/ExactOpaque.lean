import Langlands.Tactic.AbstractDefinitionalEquality
import Lean.Elab.Tactic.ElabTerm

/-!
# Closing a goal by a conversion with selected constants kept opaque

`exact_opaque [c₁, …, cₙ] e` closes the main goal with the proof `e` of a definitionally equal
proposition. The conversion between the type of `e` and the goal is checked by the kernel in an
auxiliary theorem in which the constants `c₁, …, cₙ` are parameters (`castWithOpaque` of the module
`Langlands.Tactic.AbstractDefinitionalEquality`), so that the kernel does not unfold them.

This is useful when the two propositions differ only in subterms whose comparison is cheap, such
as implicit objects given by abbreviations, while a heavy constant occurs under structure
projections in both: the kernel unfolds projection applications before comparing their
arguments, and unfolding a constant such as a composition isomorphism `Eq.rec`-cast along a
nontrivial equation of morphisms makes it attempt an expensive failing definitional check of that
equation.
-/

namespace Langlands.Tactic

open Lean Meta Elab Tactic

/-- `exact_opaque [c₁, …, cₙ] e` closes the goal with `e`, whose type must be definitionally equal
to the goal; the kernel checks the conversion with the constants `cᵢ` as parameters. -/
elab "exact_opaque " "[" cs:ident,* "]" e:term : tactic => withMainContext do
  let names ← cs.getElems.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let g ← getMainGoal
  let proof ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  g.assign (← castWithOpaque names proof (← g.getType))
  replaceMainGoal []

end Langlands.Tactic
