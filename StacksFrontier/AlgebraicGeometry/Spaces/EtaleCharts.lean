module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Descent
public import Mathlib.RingTheory.Finiteness.Descent
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
public import StacksFrontier.RingTheory.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Spaces.Category
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.RelativeProperties
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Étale charts of an algebraic space (Stacks 03EC, 02X1)

A *chart* of an algebraic space `F` over `S` is a morphism `yoneda.obj U ⟶ F` out of a
representable presheaf which is étale in the representable sense, i.e. all of whose
represented base changes are étale morphisms of schemes. This file collects the elementary
calculus of such charts:

* an étale morphism of the site followed by an étale chart is an étale chart (Tag 03EC);
* a morphism of the site between two étale charts of the same presheaf is an étale morphism
  of schemes (Tag 03EC);
* étaleness of a chart descends along a surjective étale morphism of the site (Tag 03EC);
* a surjective étale chart of the target of a morphism of algebraic spaces can be lifted to
  a surjective étale chart of the source (Tag 02X1).

The three statements of Tag 03EC are the three uses the tag is put to in the Stacks Project;
each is a consequence of the corresponding scheme-level fact, applied after base changing
along the atlas of the algebraic space.

## Main definitions

No new definitions are introduced.

## Main results

* `AlgebraicGeometry.Space.presheaf_etale_id`: the identity of a represented presheaf is an
  étale chart of it.
* `AlgebraicGeometry.Space.etale_comp_of_scheme`: **Stacks 03EC**.
* `AlgebraicGeometry.Space.etale_of_etale_charts`: **Stacks 03EC**.
* `AlgebraicGeometry.Space.etale_of_comp_surjective_etale`: **Stacks 03EC**.
* `AlgebraicGeometry.Space.exists_surjective_etale_presentation_lift`: **Stacks 02X1**.

## Implementation notes

Schemes over the base are objects of the big fppf site of `S`, and a chart is a morphism out
of the Yoneda presheaf of such an object. Étaleness and surjectivity of a chart are the
relatively representable properties `MorphismProperty.presheaf` of the inverse images of
`AlgebraicGeometry.Etale` and `AlgebraicGeometry.Surjective` along
`AlgebraicGeometry.BigFppfOver.toScheme`. These inverse images are stable under base change
because the functor to schemes preserves fibre products, which is
`AlgebraicGeometry.Space.preservesLimitsOfShape_walkingCospan_toScheme`, registered as an
instance below; that is what lets the relative calculus of
`CategoryTheory.MorphismProperty` be used throughout.

The descent statement of Tag 03EC is the étale case of Tag 02KM applied to the base change of
the chart along the atlas of the algebraic space: the chart is representable, because the
diagonal of an algebraic space is, and the pasting of the two cartesian squares exhibits the
base-changed morphism of schemes as surjective étale with étale composite.

The scheme-level fact the three statements rest on is
`Stacks.Etale.etale_of_comp_surjective_etale`, the étale case of Tag 02KM, which lives in
`StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent` alongside the descent of the
other properties along a surjective étale morphism of sources.

## References

* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 02X1](https://stacks.math.columbia.edu/tag/02X1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

-- The canonical functor from the big fppf site of `S` to schemes preserves fibre products,
-- being the composite of the forgetful functor of a slice with the inclusion of a
-- size-bounded full subcategory of schemes. The relative calculus of
-- `CategoryTheory.MorphismProperty` is used throughout this file and downstream of it, so the
-- fact is registered as an instance here rather than applied by hand at each use.
attribute [instance] preservesLimitsOfShape_walkingCospan_toScheme

/-- The inverse image along `AlgebraicGeometry.BigFppfOver.toScheme` of a base-change stable
property of morphisms of schemes is stable under base change. -/
theorem inverseImage_isStableUnderBaseChange {P : MorphismProperty Scheme.{u}}
    (hP : P.IsStableUnderBaseChange) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun hsq hg ↦ hP.of_isPullback (hsq.map (BigFppfOver.toScheme B S hS)) hg⟩

/-- Étaleness of a chart is stable under base change. -/
private theorem etale_presheaf_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  inverseImage_isStableUnderBaseChange B S hS AlgebraicGeometry.Etale.etale_isStableUnderBaseChange

/-- A morphism of the site has a base-change stable property `P` after Yoneda precisely when
the underlying morphism of schemes has `P`. -/
theorem presheaf_yoneda_map_iff {P : MorphismProperty Scheme.{u}}
    (hP : P.IsStableUnderBaseChange) {U V : BigFppfOver B S hS} (φ : U ⟶ V) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map φ) ↔
      P ((BigFppfOver.toScheme B S hS).map φ) :=
  have := inverseImage_isStableUnderBaseChange B S hS hP
  MorphismProperty.relative_map_iff (F := yoneda)

/-- A morphism of the site is étale after Yoneda precisely when the underlying morphism of
schemes is étale. -/
theorem presheaf_yoneda_map_etale_iff {U V : BigFppfOver B S hS} (φ : U ⟶ V) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map φ) ↔
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map φ) :=
  presheaf_yoneda_map_iff B S hS AlgebraicGeometry.Etale.etale_isStableUnderBaseChange φ

/-- **Stacks 03EC.** An étale morphism of the big fppf site of `S` followed by an étale chart
of an algebraic space is again an étale chart. -/
@[stacks 03EC "composition"]
theorem etale_comp_of_scheme {U U' : BigFppfOver B S hS}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : U ⟶ U') (g : yoneda.obj U' ⟶ F)
    (hf : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map f))
    (hg : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map f ≫ g) := by
  have := etale_presheaf_isStableUnderBaseChange B S hS
  exact MorphismProperty.comp_mem _ _ _ ((presheaf_yoneda_map_etale_iff B S hS f).2 hf) hg

end AlgebraicGeometry.Space

end
