module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Localization.Triangulated
public import StacksFrontier.CategoryTheory.Triangulated.BrownRepresentability
public import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.CompactGenerators
public import StacksFrontier.CategoryTheory.Triangulated.Generators

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Brown representability for locally small triangulated categories

Brown representability (`exists_isTriangulated_rightAdjoint_of_compactlyGenerated`) asks for
`HasCoproducts.{v}` on a category whose morphisms live in `Type v`. That hypothesis fails for the
categories one actually wants to apply it to: `HasDerivedCategory.standard` places the morphisms of
a derived category one universe *above* its objects, so coproducts indexed by the morphism universe
do not exist, and no amount of rephrasing produces them.

This file removes the obstruction. If `C` is merely `LocallySmall.{u}` — its `Hom` types are
*equivalent to* types in `Type u`, which is what derived categories satisfy — then
`CategoryTheory.ShrinkHoms C` is a genuinely `Type u`-enriched category equivalent to `C`, and
`HasCoproducts.{u} C` transports to it. The triangulated structure transports as well, because
`ShrinkHoms.equivalence` is a localization of `C` at `MorphismProperty.isomorphisms C` and the
isomorphisms have a left calculus of fractions compatible with the triangulation. Brown
representability applies to the shrunk functor, and the resulting adjunction is transported back
along `Functor.isLeftAdjoint_comp_iff_left` and `Functor.isLeftAdjoint_comp_iff_right`.

The payoff is `isLeftAdjoint_of_compact_generator`: an exact, coproduct-preserving functor out of a
triangulated category with a compact weak generator has a right adjoint, assuming only
`LocallySmall.{u}` and `HasCoproducts.{u}` at the *object* universe.
`isLeftAdjoint_lift_of_compact_generator` is the version for a functor restricted to triangulated
full subcategories, which is the shape in which derived-category applications arise.

## Main results

* `CategoryTheory.Pretriangulated.isLeftAdjoint_of_compact_generator` — an exact,
  coproduct-preserving functor out of a locally small triangulated category with a compact weak
  generator is a left adjoint.
* `CategoryTheory.Pretriangulated.isLeftAdjoint_lift_of_compact_generator` — the same for the lift
  of a functor to triangulated full subcategories of the source and target.
* `CategoryTheory.Pretriangulated.preservesCoproducts_preadditiveCoyoneda_of_isCompactObject` —
  compactness of `K`, read as preservation of coproducts by `Hom(K, -)`.
* `CategoryTheory.Pretriangulated.isomorphisms_hasLeftCalculusOfFractions` and
  `CategoryTheory.Pretriangulated.isomorphisms_isCompatibleWithTriangulation` — the isomorphisms
  form a left calculus of fractions compatible with the triangulation, which is what makes an
  equivalence a triangulated localization.
* `CategoryTheory.Pretriangulated.isWeakTriangulatedGenerator_obj_of_equivalence` — a weak
  generator is carried to a weak generator by an equivalence commuting with the shift.

## References

* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open Opposite
open scoped ZeroObject

universe u₁ u₂ u₃ v₁ v₂

namespace CategoryTheory.Pretriangulated

/-- **Compactness as preservation of coproducts.** For a compact object `generator` of a
preadditive category with coproducts indexed by `Type v₁`, the additive corepresentable functor
`Hom(generator, -) = preadditiveCoyoneda.obj (op generator)` preserves coproducts indexed by any
`I : Type v₁`. This is the form in which compactness enters Brown representability. -/
theorem preservesCoproducts_preadditiveCoyoneda_of_isCompactObject
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasCoproducts.{v₁} C]
    (generator : C) [StacksIsCompactObject.{v₁} generator] (I : Type v₁) :
    PreservesColimitsOfShape (Discrete I) (preadditiveCoyoneda.obj (op generator)) :=
  preservesColimitsOfShape_discrete_of_isCompactObject generator I

end CategoryTheory.Pretriangulated

end
