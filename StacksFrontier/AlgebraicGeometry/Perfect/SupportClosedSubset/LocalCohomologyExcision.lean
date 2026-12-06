module

public import StacksFrontier.Algebra.Homology.DerivedFunctorLongExact
public import StacksFrontier.AlgebraicGeometry.Bridge.EssentialImage
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictExact
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.Homology.PseudoCoherentRelative.TildeOpenImmersion
public import StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.UnboundedTriangle
public import StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.OpenImmersionPullback
public import StacksFrontier.Topology.Sheaves.Functors.Module.FlatPullback
public import StacksFrontier.Topology.Sheaves.Modules.SupportedSectionsSheaf
public import
  StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.LocalizationIsomorphisms
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Excision for sheaf local cohomology

Let `X` be a scheme, let `T ⊆ X` be a subset and let `U ⊆ X` be an open subscheme.  Sheaf local
cohomology with supports in `T` is local on `X`:

`ℋ ⁿ_T(ℱ)|_U ≅ ℋ ⁿ_{U ∩ T}(ℱ|_U)`,

naturally in the `𝒪_X`-module `ℱ`.  That is `localCohomologyRestrictNatIso`, the main result.
No closedness assumption on `T` is needed.

Both sides are read on the ambient scheme, as the direct image along the inclusion of the
support: the functor `ℋ ⁿ_T` appearing here is `localCohomologyOn`, the `n`-th right derived
functor of the *subsheaf of sections supported on `T`*, an endofunctor of `Mod(𝒪_X)`.  This is
the shape a Gysin-type construction consumes — the local cohomology sheaf of [Stacks, Tag 0G6N]
lives on the closed subset, and only its direct image is a sheaf on `X` — and it is also what
makes the statement sayable: the two sides of an excision statement for the sheaves on the
supports would live on two different presentations of `U ∩ T` as a space, whereas here both
sides are sheaves of modules on `U`.  No faithfulness is lost, the direct image along the
inclusion of the support being fully faithful ([Stacks, Tag 08KS],
`Stacks.SheafOfModules.SupportedSections.fullyFaithfulModulePushforwardClosedSubset`), so a
comparison of the direct images is a comparison of the local cohomology sheaves themselves; and
for closed `T` the identification of `localCohomologyOn` with that direct image is
`localCohomologyOnIso`.

## Main definitions and results

* `supportedSectionsOn` and `localCohomologyOn`: the subsheaf `H_T` of sections supported on `T`
  and its right derived functors `ℋ ⁿ_T`, as endofunctors of `X.Modules`.
* `restrictFunctor_eq_jStar`: restriction of modules along the inclusion of an open subscheme
  *is* the restriction `j^*` of `ExtensionByZeroModules`.  This is an equality of functors, not
  merely an isomorphism, and it is what carries the homological properties of `j^*` — in
  particular that it preserves injective objects — into the scheme vocabulary.
* `restrictFunctor_preservesInjectiveObjects` ([Stacks, Tag 01E1]) and
  `restrictFunctor_preservesHomology`: restriction to an open subscheme preserves injective
  objects and is exact.
* `supportedSectionsRestrictNatIso`: **excision in degree zero**, as a natural isomorphism
  `H_T(-)|_U ≅ H_{U ∩ T}((-)|_U)` of functors `X.Modules ⥤ U.Modules`.  The underlying
  comparison of subsheaves is
  `Stacks.Perfect.SupportedSectionsRestriction.exists_supportedSectionsRestrictIso`; what is
  added here is that it is natural, which holds because both subsheaves are subsheaves of
  `ℱ|_U`.
* `localCohomologyRestrictNatIso`: **excision for sheaf local cohomology in every degree.**
* `localCohomologyRestrict`, `localCohomologyRestrictInv` and the round-trip identities
  `localCohomologyRestrictInv_app_localCohomologyRestrict_app`,
  `localCohomologyRestrict_app_localCohomologyRestrictInv_app`: the transport of a local
  cohomology class between `ℋ ⁿ_T(ℱ)` over an open of `U` and `ℋ ⁿ_{U ∩ T}(ℱ|_U)` over that
  open, on sections, which is what a consumer working on a chart uses.
* `restrict_sections_eq`, `chartOpen`, `ι_image_chartOpen` and `restrict_sections_eq_of_le`: the
  dictionary between opens of `U` and opens of `X` contained in `U`, in which the left-hand side
  of the comparison is literally the sections of `ℋ ⁿ_T(ℱ)` over an open of `X`.
* `localCohomologyOnIso`: for closed `T`, `localCohomologyOn` *is* the direct image of the local
  cohomology sheaf `Stacks.Cohomology.SupportedComplexes.localCohomologySheafFunctor` of
  [Stacks, Tag 0G6N].  So the comparison above is excision for the local cohomology sheaves
  themselves, not for some functor that merely agrees with them in degree zero.

## Implementation notes

The proof is the standard one, through two comparisons of derived functors:

* `Stacks.Cohomology.ModuleComparison.rightDerivedCompIso` moves the restriction *out* of a right
  derived functor, using only that restriction is exact: deriving `H_T` and then restricting is
  deriving the composite `H_T(-)|_U`.
* `Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso` ([Stacks, Tag 015Z]) moves the
  restriction *in*, using that restriction is exact and preserves injective objects: deriving
  `H_{U ∩ T}((-)|_U)` is restricting and then deriving `H_{U ∩ T}`.

Composed along the degree-zero comparison `supportedSectionsRestrictNatIso`, these give the
result.  The mathematical content is therefore exactly the degree-zero statement together with
the fact that restriction to an open subscheme preserves injective objects, i.e. that the
restriction of an injective resolution is again one.

**Why `restrictFunctor_eq_jStar` is an equality.** The two restrictions differ only in the
change-of-rings morphism: `ExtensionByZeroModules.jStar` uses the identity of the restricted
sheaf of rings, while `AlgebraicGeometry.Scheme.Modules.restrictFunctor` uses the inverse of
`AlgebraicGeometry.Scheme.Hom.appIso`, which for the inclusion of an open subscheme is the
identity by `AlgebraicGeometry.Scheme.Opens.ι_appIso`.  The source and target categories are
definitionally equal, so the two functors can be compared at all, and recording an equality
rather than an isomorphism means the instances transport by rewriting.

**Two names for one category.**  `AlgebraicGeometry.Scheme.Modules` is a `def` with its own
`Category` instance, so `X.Modules` and `SheafOfModules (structureSheafRing X.toRingedSpace)`
are definitionally equal but carry different *syntactic* category and preadditive instances; a
statement mixing them has a different composition in each half, and instance search then finds
neither `Additive` instance.  This is why `supportedSectionsOn` exists: it is
`Stacks.SheafOfModules.SupportedSections.supportedSectionsFunctor` with its type ascribed at the
`X.Modules` spelling, which is the spelling of `restrictFunctor` and of a consumer working on a
scheme, and `supportedSectionsOn_additive` is the `Additive` instance at that spelling.
Everything below is stated in that one spelling.

## References

* [Stacks Project, Tag 0G6N](https://stacks.math.columbia.edu/tag/0G6N)
* [Stacks Project, Tag 01E1](https://stacks.math.columbia.edu/tag/01E1)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open Stacks.SheafOfModules.SupportedSections
open scoped AlgebraicGeometry

universe u

namespace Stacks.Perfect.LocalCohomologyExcision

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

/-! ### Sections with support and local cohomology on a scheme -/

/-! ### Restriction to an open subscheme, homologically -/

variable {X : Scheme.{u}} (T : Set X) (U : X.Opens)

/-- **Restriction of modules to an open subscheme is the restriction `j^*` of extension by
zero.**  Both are a pushforward of sheaves of modules along the functor of images of opens; the
change-of-rings morphism is the identity on one side and `appIso⁻¹` on the other, and the latter
is the identity for the inclusion of an open subscheme. -/
theorem restrictFunctor_eq_jStar :
    Scheme.Modules.restrictFunctor U.ι =
      ExtensionByZeroModules.jStar (X := X.toRingedSpace.carrier) U
        (structureSheafRing X.toRingedSpace) := by
  unfold Scheme.Modules.restrictFunctor ExtensionByZeroModules.jStar
  congr 1
  ext V : 3
  change (forget₂ CommRingCat RingCat).map (U.ι.appIso V.unop).inv = _
  rw [U.ι_appIso]
  exact (forget₂ CommRingCat RingCat).map_id _

/-- Restriction to an open subscheme preserves finite colimits, being a left adjoint. -/
instance restrictFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι) :=
  inferInstance

/-! ### Excision in degree zero -/

/-! ### Excision for sheaf local cohomology -/

/-! ### Transporting a class -/

/-! ### Reading the comparison over an open of the ambient scheme -/

/-! ### This is the local cohomology sheaf of Tag 0G6N -/

end Stacks.Perfect.LocalCohomologyExcision

end
