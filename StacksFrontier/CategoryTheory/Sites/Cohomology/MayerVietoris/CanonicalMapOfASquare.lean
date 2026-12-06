module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Square
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.CategoryTheory.Functor.Derived.LocalizationLeftKanExtension
public import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelianSmall
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived functors from K-injective resolutions, and the Mayer–Vietoris map at a ringed site

The first part of this file concerns an arbitrary abelian category `𝒜`. A functor out of the
unbounded homotopy category of `𝒜` has a pointwise right derived functor as soon as every complex
admits a K-injective resolution, and that derived functor is computed by K-injective complexes;
in a Grothendieck abelian category every complex admits a K-injective resolution. It also
records that an additive functor identifies the image of a binary biproduct with the biproduct of
the images.

The second part specializes the sections functors of
`Stacks.MayerVietoris.CanonicalMapOfComplexes` and its canonical map of complexes
`I(X) ⟶ C(β)[-1]` to the structure sheaf of a bundled `AlgebraicGeometry.RingedSite` `S`. Here a
square of the site has `sq.X₁, sq.X₂, sq.X₃, sq.X₄` equal to `E, Y, Z, X`, and `C(β)[-1]` is
`CochainComplex.mappingCocone β`.

## Main results

* `hasPointwiseRightDerivedFunctor_of_kInjectiveResolutions` and
  `isIso_unit_app_of_isKInjective`: existence of a pointwise right derived functor from
  K-injective resolutions, and its computation on a K-injective complex.
* `exists_quasiIso_isKInjective`: every complex in a Grothendieck abelian category admits a
  K-injective resolution.
* `isIso_biprodComparison`, `isIso_map_biprod_map` and `hom_ext_of_additive` describe the
  comparison between the image of a binary biproduct under an additive functor and the
  biproduct of the images.

## Main definitions

* `sections`, `sectionsComplex`, `sectionsRestriction` and `sectionsRestrictionComplex` are
  the sections functors of
  `Stacks.MayerVietoris.CanonicalMapOfComplexes` at the structure sheaf of `S`.
* `cSquare` is the canonical map of complexes `I(X) ⟶ C(β)[-1]` at the structure sheaf of `S`.

## References

* [Stacks Project, Tag 0F16](https://stacks.math.columbia.edu/tag/0F16)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pretriangulated

namespace Stacks.Cohomology.MayerVietoris

universe v₁ v₂ v₃ u₁ u₂ u₃ u v w r

attribute [local instance] HasDerivedCategory.standard

section Wrappers

/-- A K-injective complex computes any right derived functor on the unbounded homotopy
category. -/
theorem isIso_unit_app_of_isKInjective
    {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory 𝒜 (ComplexShape.up ℤ) ⥤ H)
    (h : ∀ K : CochainComplex 𝒜 ℤ, ∃ (I : CochainComplex 𝒜 ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    {D : Type u₃} [Category.{v₃} D] (L : HomotopyCategory 𝒜 (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ))]
    (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ))]
    (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    IsIso (α.app ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v₁,
    v₂, v₃, u₁, u₂, u₃} F h).2 L RF α I ‹_›

/-- Every complex in a Grothendieck abelian category admits a K-injective resolution. -/
theorem exists_quasiIso_isKInjective (𝒜 : Type u₁) [Category.{v₁} 𝒜] [Abelian 𝒜]
    [IsGrothendieckAbelian.{u₃} 𝒜] (K : CochainComplex 𝒜 ℤ) :
    ∃ (I : CochainComplex 𝒜 ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨(Stacks.Injectives.kInjectiveResolutionFunctor 𝒜).obj K,
    (Stacks.Injectives.kInjectiveResolutionInclusion 𝒜).app K, inferInstance, inferInstance⟩

section Biproducts

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasBinaryBiproducts A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasBinaryBiproducts B]
  (F : A ⥤ B) [F.Additive]

end Biproducts

end Wrappers

variable {S : AlgebraicGeometry.RingedSite.{u, w, r}}

section Chain

variable [HasSheafify S.J AddCommGrpCat.{v}]
  [S.J.WEqualsLocallyBijective AddCommGrpCat.{v}]

variable (sq : Square S.C)

end Chain

end Stacks.Cohomology.MayerVietoris

end
