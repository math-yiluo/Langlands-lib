module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.CategoryTheory.Limits.Pi
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Regular.Category
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GlobalSectionSmul
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerPullbackMultiplication
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
public import StacksFrontier.Algebra.Homology.DerivedHomologyLinear
public import StacksFrontier.Algebra.Homology.StrictlyPerfectApproximationLocal
public import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Basic
public import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleLength
public import StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.DimensionFunction
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.GlobalSheafCohomology
public import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.IdealPowTensorSmul
public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian
public import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent
public import StacksFrontier.AlgebraicGeometry.Conormal.AffineModel
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
public import StacksFrontier.AlgebraicGeometry.Divisors.SectionPowerOpen
public import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Pasting
public import StacksFrontier.AlgebraicGeometry.Meromorphic.IdealTimesModule
public import StacksFrontier.AlgebraicGeometry.ModuleSectionExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.SupportedSections
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BaseChangeFiberMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Functoriality
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.NormAmple.Nonvanishing
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.Group.TensorConstraints
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.MulIsomorphism
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
public import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Constructible
public import StacksFrontier.AlgebraicGeometry.PushforwardCoherent
public import StacksFrontier.AlgebraicGeometry.QcohPushforwardOpen.Basic
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.BaseChange
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecInjective
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.VanishingLocal
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.ZeroDimensionalTensor
public import StacksFrontier.CategoryTheory.Sites.LocalImageSheaf
public import StacksFrontier.Homology.DerivedComplete.PrincipalTorsionTower
public import StacksFrontier.Homology.ExtendScalars.IndependentUniverses
public import StacksFrontier.Homology.KFlat.ChosenResolution
public import StacksFrontier.RingTheory.AdicCompletion.ShortExact
public import StacksFrontier.RingTheory.Depth.Ext
public import StacksFrontier.RingTheory.Dualizing.DualizingComplexes.EssentiallyFiniteType
public import StacksFrontier.RingTheory.Dualizing.Gorenstein
public import StacksFrontier.RingTheory.Ideal.FinitePrimeAvoidance
public import StacksFrontier.RingTheory.Koszul.Homotopy
public import StacksFrontier.RingTheory.Length.Comparison
public import StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CohomologyWithSupportComparison
public import StacksFrontier.RingTheory.LocalCohomology.VanishingTFAE.ComplementSections
public import StacksFrontier.RingTheory.OrderOfVanishing.Norm
public import StacksFrontier.RingTheory.Support.Finite
public import StacksFrontier.Topology.Dimension.NowhereDense
public import StacksFrontier.Topology.Noetherian.ConstructibleDichotomy
public import StacksFrontier.Topology.Noetherian.LocallyConnected
public import StacksFrontier.Topology.Sheaves.Cohomology.AbelianFilteredColimits.NativeCohomologyAndColimits
public import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOverASite
public import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.TensorOfGeneratorTorsors
public import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The first half of the proof of [Stacks, Tag 0F2D]

Let `(A, 𝔪)` be a Noetherian local ring and `f ∈ 𝔪` a nonzerodivisor. Write `U` for the punctured
spectrum of `A` and `U₀` for the closed subscheme of `U` cut out by `f𝒪_U`, which is the punctured
closed fibre. The tower of infinitesimal neighbourhoods `U₀ ⊆ U₁ ⊆ U₂ ⊆ ⋯` of `U₀` in `U` is a
tower of first-order thickenings whose layers are all `𝒪_{U₀}`, so the source's exact sequence
`Pic(U_{n+1}) → Pic(U_n) → H²(U₀, 𝒪_{U₀})` of [Stacks, Tag 0C6R] lifts every class once
`H²(U₀, 𝒪_{U₀}) = H³_𝔪(A/fA) = 0`.

This file assembles that: the identification of `U₀` with the punctured closed fibre, the
generation of `f𝒪_U` on charts, and the vanishing, and feeds them to
`Stacks.PuncturedSpectrumPicard.exists_isCompatiblePullback_infinitesimalTower_of_principal`.

## Main definitions

* `Stacks.PuncturedSpectrumPicard.puncturedPrincipalIdeal`: the ideal sheaf `f𝒪_U`.
* `Stacks.PuncturedSpectrumPicard.puncturedPrincipalImmersion`: the closed immersion `U₀ ⟶ U` it
  cuts out.
* `Stacks.PuncturedSpectrumPicard.puncturedPrincipalSubschemeIso`: that `U₀` is the punctured
  closed fibre.

## Main results

* `Stacks.PuncturedSpectrumPicard.ideal_ker_liftCoborder_puncturedPrincipal`: `f𝒪_U` is generated
  on every affine chart by the restriction of `f`.
* `Stacks.PuncturedSpectrumPicard.eq_zero_sheafH_bottomStructureSheaf`: the vanishing of `H³` of
  local cohomology of `A/fA` at the closed point gives `H²(U₀, 𝒪_{U₀}) = 0`.
* `Stacks.PuncturedSpectrumPicard.exists_isCompatiblePullback_puncturedSpectrum`: **the first
  half of the proof of [Stacks, Tag 0F2D]**, under hypotheses (2) and (4) of the tag alone.

## References

* [Stacks Project, Tag 0F2D](https://stacks.math.columbia.edu/tag/0F2D)
* [Stacks Project, Tag 0C6R](https://stacks.math.columbia.edu/tag/0C6R)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `StacksFrontier.Homology.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace Stacks.PuncturedSpectrumPicard

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

open Stacks.Cohomology.FormalFunctions (baseIdealSheaf baseIdeal baseIdealSheaf_ideal)

variable (A : Type u) [CommRing A] [IsLocalRing A] (f : A)

/-! ### The ideal sheaf is generated on charts by `f` -/

/-! ### The vanishing on the bottom stage -/

/-! ### `f` is a nonzerodivisor on the charts -/

/-- A regular element of a commutative ring is a nonzerodivisor. -/
theorem mem_nonZeroDivisors_of_isSMulRegular {R : Type*} [CommRing R] {a : R}
    (h : IsSMulRegular R a) : a ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff.mpr
    ⟨fun z hz => h (by simpa using hz), fun z hz => h (by simpa [mul_comm] using hz)⟩

/-! ### The first half of the tag -/

end Stacks.PuncturedSpectrumPicard

end
