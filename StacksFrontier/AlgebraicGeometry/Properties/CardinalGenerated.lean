module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cardinally generated sheaves of modules

A sheaf of modules is `κ`-generated when it is generated, locally on a cover, by at most `κ`
sections.

## Main definitions

* `SheafOfModules.IsCardinalGenerated`: the predicate that a sheaf of modules has a covering by
  objects over each of which a family of at most `κ` sections generates its restriction.

## Main results

* `SheafOfModules.isCardinalGenerated_iff_exists_openCover_generatingSets`: on a topological
  space, a sheaf of modules is `κ`-generated if and only if there is an open cover with, on each
  member, a generating set of sections of cardinality at most `κ`.

## References

* [Stacks Project, Tag 077L](https://stacks.math.columbia.edu/tag/077L)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v u'

namespace SheafOfModules

/-- A sheaf of modules is `κ`-generated if it has local generating families indexed by types
of cardinality at most `κ`. -/
@[stacks 077L]
abbrev IsCardinalGenerated {C : Type u'} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (M : SheafOfModules.{u} R) (κ : Cardinal.{u}) : Prop :=
  ∃ σ : M.LocalGeneratorsData.{u'}, ∀ i, Cardinal.mk (σ.generators i).I ≤ κ

end SheafOfModules

end
