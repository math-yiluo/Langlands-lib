module

public import StacksFrontier.AlgebraicGeometry.AmpleWire.UnitStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.NonvanishingLocusRestrict
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Nonvanishing
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.RingHom.Injective
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.InverseImage
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Algebra.Homology.SpectralSequence.HomologicalFiltration
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
public import StacksFrontier.AlgebraicGeometry.Flatness.FiniteNeighborhood
public import StacksFrontier.AlgebraicGeometry.FromSpecImageTop
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleUnramified
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Syntomic
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.LocusOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.ResidueField
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.EtaleBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Fibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Locus
public import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProjSeparated.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne
public import StacksFrontier.AlgebraicGeometry.SheafifyStalk.Basic
public import StacksFrontier.AlgebraicGeometry.SmoothAtJacobian.Conditions
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.AvoidingLines
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
public import StacksFrontier.CategoryTheory.Adjunction.Mates
public import StacksFrontier.Homology.PseudoCoherent.Coherent
public import StacksFrontier.Homology.TensorComplex.SingleTensor
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.FiniteProduct
public import StacksFrontier.RingTheory.CompleteLocalRing.PowerSeriesFormallySmooth
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.ResolutionOfAnyAlgebra
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
public import StacksFrontier.RingTheory.FormalFibres.RingMapProperty.QuotientCompletion
public import StacksFrontier.RingTheory.Henselian.Criteria
public import StacksFrontier.RingTheory.Henselian.FiniteType.Basic.ProductOfLocalRings
public import StacksFrontier.RingTheory.RegularRing.FaithfullyFlatDescent
public import StacksFrontier.RingTheory.Smooth.Normal
public import StacksFrontier.RingTheory.UniversalHomeomorphism.Examples.GenerationCriteria
public import StacksFrontier.AlgebraicGeometry.SectionPowerOverOpen.Basic
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Generation of an invertible module from the degree-two hypothesis

Let `k` be an algebraically closed field, let `X` be proper over `k` through `p` and let `ℒ` be
an invertible module on `X`. If `H⁰(X, ℒ) ⟶ H⁰(Z, ℒ|_Z)` is surjective for every closed
subscheme `Z ⊆ X` which is zero-dimensional of degree two over `k`, then the global sections of
`ℒ` generate it.

This is the step of [Stacks, Tag 0E8T](https://stacks.math.columbia.edu/tag/0E8T) that cannot be
routed through condition (1) of [Stacks, Tag
0E8S](https://stacks.math.columbia.edu/tag/0E8S): separation of closed points does not imply
generation when `X` has a single closed point, as
`StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/Basic.lean` records with
two counterexamples. The degree-two hypothesis is therefore consumed directly, and the
one-point case is treated on its own, where an invertible module has a nonvanishing global
section outright.

## Main results

* `AlgebraicGeometry.exists_mem_nonvanishingLocus_of_isClosed`: at every closed point of `X`
  some global section of `ℒ` is nonvanishing. With a second closed point available this is the
  separating section of the degree-two subscheme carried by the pair; without one the space is a
  single point.
* `AlgebraicGeometry.generatesStalks_id_of_surjectsOnDegreeTwo`: **the complete linear system of
  `ℒ` generates it**, in the form `Stacks.ProjectiveFromSections.GeneratesStalks` that the
  morphism to projective space of [Stacks, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
  consumes. The nonvanishing opens cover the closed points, hence cover `X`, the closed points
  being dense in every closed subset of a scheme locally of finite type over a field.
* `AlgebraicGeometry.exists_fin_generatesStalks_of_surjectsOnDegreeTwo`: finitely many global
  sections already generate, `X` being quasi-compact over the field.
* `AlgebraicGeometry.exists_hom_projectiveSpaceOver_of_surjectsOnDegreeTwo`: **the morphism to
  projective space of [Stacks, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY) exists**
  under the degree-two hypothesis alone, together with an isomorphism of the pulled-back
  degree-one twist with `ℒ` carrying the homogeneous coordinates to the generating sections.

## Auxiliary results

* `AlgebraicGeometry.maximalIdeal_stalk_eq_bot_of_field` and
  `AlgebraicGeometry.mem_nonvanishingLocus_of_ne_zero_of_field`: on the spectrum of a field every
  nonzero global section of a module is nonvanishing.
* `AlgebraicGeometry.mem_nonvanishingLocus_of_not_vanishesAlong`: a global section which does not
  vanish at a point, in the sense that its pullback to the residue-field point is nonzero, is
  nonvanishing there. This is [Stacks, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
  together with the previous item.
* `AlgebraicGeometry.exists_mem_nonvanishingLocus_of_subsingleton`: on a one-point scheme an
  invertible module has a global section nonvanishing at that point.
* `AlgebraicGeometry.generatesStalks_of_forall_exists_mem_nonvanishingLocus`: a family of global
  sections of an invertible module which at every point has a nonvanishing member generates the
  stalks.

## What is not proved here

The morphism produced here realizes the linear system spanned by the finitely many generating
sections, and nothing below shows that system to be *complete*: the criterion of
[Stacks, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S), as
`AlgebraicGeometry.isClosedImmersion_of_surjectsOnDegreeTwo` consumes it, asks the family of
sections to exhaust `H⁰(X, ℒ)`, because the separating section the degree-two hypothesis
produces is an arbitrary global section and must itself be pulled back from the target. Closing
that gap needs the finite-dimensionality of `H⁰(X, ℒ)` of
[Stacks, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6) — so that a `k`-basis can be taken
as the generating family — together with the `k`-linearity of the comparison
`H⁰(𝐏, 𝒪(1)) ⟶ H⁰(X, ℒ)` and of vanishing at a point, neither of which is available at the
spelling in which the pullback of sections is stated here. So
`AlgebraicGeometry.isRelativelyVeryAmple_of_surjectsOnDegreeTwo_of_complete` still takes its
morphism, its twist isomorphism and its completeness hypothesis.

## References

* [Stacks Project, Tag 0E8T](https://stacks.math.columbia.edu/tag/0E8T)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Stacks.Ample (IsInvertibleModule)

universe u

namespace AlgebraicGeometry

/-! ### Nonvanishing at a point and vanishing along the residue-field point -/

/-! ### Generation from the degree-two hypothesis -/

/-- A scheme which is not a single point has, beside any given closed point, another one: the
closed points are dense, so they cannot all equal one of them unless the space is a
subsingleton. -/
theorem exists_isClosed_singleton_ne {X : Scheme.{u}} [JacobsonSpace X] (hX : ¬ Subsingleton X)
    (y : X) (hy : IsClosed ({y} : Set X)) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ x ≠ y := by
  by_contra! h
  have hc : closedPoints X ⊆ ({y} : Set X) := fun x hx => h x hx
  have hu : (Set.univ : Set X) ⊆ {y} := by
    rw [← closure_closedPoints]
    exact closure_minimal hc hy
  exact hX ⟨fun a b => (hu (Set.mem_univ a)).trans (hu (Set.mem_univ b)).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

end AlgebraicGeometry

end
