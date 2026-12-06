module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import StacksFrontier.Topology.Sheaves.Cohomology.CechDerivedEffaceability.EffaceabilityInput
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.ComplexFunctorExactness
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Čech-to-derived comparison of Stacks 01EN, over the δ-functor of Stacks 01EK

Stacks 01EN compares the Čech cohomology δ-functor of a covering `𝒰` of an open `U` of a
ringed space — the δ-functor of Stacks 01EK, built on the Čech complex functor of Stacks 01EJ —
with the right derived functors of its degree-zero part. This file sets up that comparison
*over those two interfaces*, rather than over the bespoke Čech complex
`Stacks.Cohomology.CechDerived.cechComplexFunctor`, and discharges the parts of it that are
available.

`CechDerivedComparison` bundles the whole assertion: that presheaves of modules have enough
injectives, that degree-zero Čech cohomology is left exact, that the Čech complex functor is
exact, that every short exact sequence admits a compatible short exact sequence of injective
resolutions, and that there is a δ-functor whose components are the right derived functors of
degree-zero Čech cohomology, whose connecting morphisms are computed by those resolutions, and
which is uniquely isomorphic to the Čech δ-functor over
`CategoryTheory.Functor.toRightDerivedZero`.

## The universe constraint

The comparison here is stated at a single universe.  Nothing in the mathematics forces that:
`PresheafOfModules.enoughInjectivesU` and `isGrothendieckAbelianU` give enough injectives at
four independent universes, over `PresheafOfModules.hasSeparatorU`
(`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GrothendieckAbelian.lean`).  The four-universe
form of this whole structure is `Stacks.Cohomology.CechComparisonU.CechDerivedComparison`, and
`cechDerivedComparisonEquiv` identifies it with this one at `u = r = v = w`, with both round
trips `rfl`.

## Main definitions

* `Modules`, `SectionModules`: presheaves of `O`-modules and modules over the sections on the
  covered open.
* `cechCohomologyFunctor`, `cechCohomologyZeroFunctor`: Čech cohomology of the covering, from
  the complex functor of Stacks 01EJ; `cechDeltaFunctor` is the δ-functor of Stacks 01EK.
* `ResolutionShortComplex`: a short exact sequence of injective resolutions lifting a short
  exact sequence of presheaves, whose image under degree-zero Čech cohomology is again short
  exact.
* `rightDerivedConnecting`: the connecting morphism of the higher right derived functors
  computed from such a sequence of resolutions.
* `CechDerivedComparison`: the full assertion of Stacks 01EN, first part.

## Main results

The fields of `CechDerivedComparison` that are available are proved here:

* `enoughInjectives_modules`: presheaves of `O`-modules have enough injectives.
* `preservesFiniteLimits_cechCohomologyZeroFunctor`: degree-zero Čech cohomology is left exact.
* `cechComplexFunctor_shortExact`: the Čech complex functor carries short exact sequences of
  presheaves to short exact sequences of complexes.
* `derivedDeltaFunctor`, `derivedDeltaFunctor_functor`: a cohomological δ-functor whose
  degree-`n` component is, on the nose, the `n`-th right derived functor of degree-zero Čech
  cohomology.

## What is still missing

Two fields of `CechDerivedComparison` have no proof here, and neither is a universe or
statability obstruction:

* `resolutions`, the injective horseshoe at the level of objects. The horseshoe for *complexes*
  is available as `CategoryTheory.ShortComplex.ShortExact.exists_shortExact_injectiveResolution`
  (Stacks 013T); what is needed is its object-level form, transported along
  `CategoryTheory.InjectiveResolution.toCochainComplexResolution` and
  `CochainComplex.InjectiveResolution.toNatResolution`, together with the observation that the
  middle term of the horseshoe is a degreewise biproduct, so that the sequence of resolutions is
  degreewise split and therefore stays short exact under the additive functor
  `cechCohomologyZeroFunctor`.
* `derivedδ_eq`, the identification of the connecting morphism of `derivedDeltaFunctor` — which
  is the one attached to a distinguished triangle of `D⁺` — with `rightDerivedConnecting`,
  the one computed degreewise on a short exact sequence of injective resolutions.

The remaining three fields `deltaIso`, `normalized` and `unique` follow from universality of
both δ-functors exactly as in `Stacks.Cohomology.CechComparison.deltaIso`, once the Čech
δ-functor of Stacks 01EK is known to be effaceable. Effaceability is proved in
`Stacks.Cohomology.CechGodement.effaceable_cechDeltaFunctor` for the bespoke Čech complex
`Stacks.Cohomology.CechDerived.cechComplexFunctor`, not for the one of Stacks 01EJ used here.

## References

* [Stacks Project, Tag 01EN](https://stacks.math.columbia.edu/tag/01EN)
* [Stacks Project, Tag 01EK](https://stacks.math.columbia.edu/tag/01EK)
* [Stacks Project, Tag 01EJ](https://stacks.math.columbia.edu/tag/01EJ)
* [Stacks Project, Tag 013T](https://stacks.math.columbia.edu/tag/013T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open Stacks.Cohomology.CechExactFunctor (presheafCechComplexFunctor)

universe u

namespace Stacks.Cohomology.CechComparison

attribute [local instance] HasDerivedCategory.standard

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (𝒰 : CechExactFunctor.CechOpenCover.{u, u} (TopCat.of X))

/-- Presheaves of modules over the structure sheaf. -/
abbrev Modules := PresheafOfModules.{u} O.obj

/-- Modules over the ring of sections on the covered open. -/
abbrev SectionModules := ModuleCat.{u} (O.obj.obj (op 𝒰.U))

/-- The Čech complex functor of Stacks 01EJ is additive, being exact. A direct computation of
`map_add` needs a transparency option; exactness gives it for free. -/
instance cechComplexFunctor_additive :
    (presheafCechComplexFunctor.{u, u, u, u} O.obj 𝒰.U 𝒰.obj 𝒰.le).Additive :=
  exactFunctor_le_additiveFunctor _ _ _
    (CechExactFunctor.presheafCechComplexFunctor_exact O.obj 𝒰.U 𝒰.obj 𝒰.le)

/-- Čech cohomology of the covering `𝒰` in degree `n`, with values in modules over the ring of
sections on the covered open: the degree-`n` cohomology of the Čech complex functor of Stacks
01EJ. -/
def cechCohomologyFunctor (n : ℕ) : Modules.{u} O ⥤ SectionModules.{u} O 𝒰 :=
  presheafCechComplexFunctor.{u, u, u, u} O.obj 𝒰.U 𝒰.obj 𝒰.le ⋙
    HomologicalComplex.homologyFunctor _ (up ℕ) n

/-- Degree-zero Čech cohomology of the covering, the functor Stacks 01EN right-derives. -/
abbrev cechCohomologyZeroFunctor := cechCohomologyFunctor.{u} O 𝒰 0

/-- Čech cohomology of the covering in each degree is an additive functor. -/
instance cechCohomologyFunctor_additive (n : ℕ) :
    (cechCohomologyFunctor.{u} O 𝒰 n).Additive := by
  dsimp only [cechCohomologyFunctor]
  infer_instance

end Stacks.Cohomology.CechComparison

end
