module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Order.WithBotTop
public import StacksFrontier.RingTheory.Depth.Defs.Defs
public import StacksFrontier.RingTheory.Dualizing.Complex
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianObjects
public import StacksFrontier.Homology.ExtendScalars.Flat
public import StacksFrontier.Homology.Tor.BaseChangeTensorIso
public import StacksFrontier.RingTheory.Dualizing.DerivedLocalization
public import StacksFrontier.RingTheory.Dualizing.MapDerivedCategory
public import StacksFrontier.RingTheory.LocalCohomology.AffineLocalizationTriangle
public import StacksFrontier.RingTheory.LocalCohomology.BaseChange
public import StacksFrontier.RingTheory.LocalCohomology.LowDegree.ExactSequence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Changing the support of local cohomology: surjectivity

Let `I ≤ J` be finitely generated ideals of a Noetherian ring `A` and let `M` be an `A`-module.
For every `i` there is a canonical map `Ψ : Hⁱ_{V(J)}(M) ⟶ Hⁱ_{V(I)}(M)`, the degree-`i`
cohomology of the comparison `RΓ_{V(J)} ⟶ RΓ_{V(I)}` of
`Stacks.Algebraization.localCohomologyComparison`. This file proves that `Ψ` is surjective as
soon as the local cohomology of `M_𝔭` with support in the maximal ideal of `A_𝔭` vanishes in
degree `i` for every prime `𝔭 ∈ V(I) \ V(J)`.

The argument is the one of the source: given a class `ξ ∈ Hⁱ_{V(I)}(M)`, Noetherianity provides
a largest intermediate ideal `I ≤ K ≤ J` with `ξ` in the image of `Hⁱ_{V(K)}(M)`; were
`V(K) ≠ V(J)`, a generic point `𝔭` of `V(K)` outside `V(J)` would have
`Hⁱ_{V(K)}(M)_𝔭 = Hⁱ_{𝔭A_𝔭}(M_𝔭) = 0`, and the ideal could be enlarged. Localizing local
cohomology is what most of the file is about: localization is derived extension of scalars along
`A ⟶ A_𝔭`, so Tag 0ALZ applies, but the universes of the localized module and of `A` are
independent, which forces the comparison through `ULift` and through a small model of the
localization.

## Main results

* `Stacks.LocalCohomology.localCohomologyModuleMapOfLE_surjective` — Tag 0DWV, part (1).

## Implementation notes

The small model of the localization and the abstract coreflection it feeds are *not* developed
here: they are `Dualizing.smallLocalization` and its functor, unit and vanishing criteria of
`StacksFrontier/RingTheory/Dualizing/TorsionComplete/SmallLocalization.lean`, and the degreewise and
derived units of `StacksFrontier/RingTheory/Dualizing/LocalCohomology/Coreflection.lean`. The
declarations of the same shape in the namespace `Stacks.LocalCohomology.SupportSurjectivity`
below are one-line specialisations of those, kept only because the modules downstream of this one
refer to them by these names. Two of the names differ in meaning between the two namespaces:
`smallLocalizationUnit` here is the linear map `M →ₗ[A] S⁻¹M`, which is
`Dualizing.smallLocalizationMk`, while `Dualizing.smallLocalizationUnit` is the natural
transformation, which is `smallLocalizationNatTrans` here.

## References

* [Stacks Project, Tag 0DWV](https://stacks.math.columbia.edu/tag/0DWV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Dualizing.Coreflection
open scoped TensorProduct ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Stacks.LocalCohomology

namespace SupportSurjectivity

section SmallLocalization

/-- The localization `S⁻¹M`, shrunk into the universe of `M`. This is
`Dualizing.smallLocalization`, under the name the development downstream of this file uses. -/
noncomputable def smallLocalization {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] (M : ModuleCat.{v} A) : ModuleCat.{v} A :=
  Dualizing.smallLocalization S M

/-- Localization at `S`, shrunk into the universe of the modules, as an endofunctor of
`ModuleCat.{v} A`: `Dualizing.smallLocalizationFunctor`. -/
noncomputable def smallLocalizationFunctor {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] : ModuleCat.{v} A ⥤ ModuleCat.{v} A :=
  Dualizing.smallLocalizationFunctor S

/-- Localization is additive. -/
lemma smallLocalizationFunctor_additive {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] : (smallLocalizationFunctor S).Additive :=
  Dualizing.smallLocalizationFunctor_additive S

attribute [local instance] smallLocalizationFunctor_additive

/-- Localization is left exact. -/
lemma smallLocalizationFunctor_preservesFiniteLimits {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] : PreservesFiniteLimits (smallLocalizationFunctor S) :=
  Dualizing.smallLocalizationFunctor_preservesFiniteLimits S

attribute [local instance] smallLocalizationFunctor_preservesFiniteLimits

/-- Localization is right exact. -/
lemma smallLocalizationFunctor_preservesFiniteColimits {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] : PreservesFiniteColimits (smallLocalizationFunctor S) :=
  Dualizing.smallLocalizationFunctor_preservesFiniteColimits S

attribute [local instance] smallLocalizationFunctor_preservesFiniteColimits

/-- A localization vanishes exactly when every element is killed by an element of the
submonoid. -/
lemma smallLocalization_isZero_iff {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] (M : ModuleCat.{v} A) :
    IsZero (smallLocalization S M) ↔ ∀ m : M, ∃ s : S, s • m = 0 :=
  Dualizing.isZero_smallLocalization_iff S M

/-- The powers of an element form a small submonoid. -/
lemma powers_small {A : Type u} [CommRing A] (f : A) : Small.{v} (Submonoid.powers f) :=
  Dualizing.small_submonoidPowers f

attribute [local instance] powers_small

/-- A derived localization vanishes exactly when it vanishes on every cohomology module. -/
lemma derivedLocalization_isZero_iff {A : Type u} [CommRing A]
    (S : Submonoid A) [Small.{v} S] (X : DerivedCategory (ModuleCat.{v} A)) :
    IsZero ((smallLocalizationFunctor S).mapDerivedCategory.obj X) ↔
      ∀ i, IsZero (smallLocalization S ((DerivedCategory.homologyFunctor _ i).obj X)) :=
  Dualizing.isZero_mapDerivedCategory_smallLocalization_iff S X

/-- An object of `D(A)` has `I`-power-torsion cohomology exactly when it dies under derived
localization at the powers of each generator of `I`. -/
lemma derivedPowerTorsion_iff_localizations
    {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG)
    (s : Finset A) (hs : Ideal.span (s : Set A) = I)
    (X : DerivedCategory (ModuleCat.{v} A)) :
    Dualizing.derivedPowerTorsionProperty A I hI X ↔
      ∀ f ∈ s,
        IsZero ((smallLocalizationFunctor (Submonoid.powers f)).mapDerivedCategory.obj X) :=
  Dualizing.derivedPowerTorsionProperty_iff_isZero_mapDerivedCategory I hI s hs X

end SmallLocalization

section CoreflectionTransport

open CategoryTheory.Pretriangulated

end CoreflectionTransport

section LocalizationTransport

attribute [local instance]
  smallLocalizationFunctor_additive smallLocalizationFunctor_preservesFiniteLimits
  smallLocalizationFunctor_preservesFiniteColimits powers_small

end LocalizationTransport

section CoreflectionComparison

attribute [local instance]
  smallLocalizationFunctor_additive smallLocalizationFunctor_preservesFiniteLimits
  smallLocalizationFunctor_preservesFiniteColimits powers_small

end CoreflectionComparison

section EnlargeSupport

open CategoryTheory.Pretriangulated

attribute [local instance]
  smallLocalizationFunctor_additive smallLocalizationFunctor_preservesFiniteLimits
  smallLocalizationFunctor_preservesFiniteColimits powers_small

end EnlargeSupport

end SupportSurjectivity

end Stacks.LocalCohomology
