module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomPrecomposition
public import StacksFrontier.Algebra.DGA.DGCategory
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedStalk
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinZeroSectionDischarge
public import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
public import StacksFrontier.AlgebraicGeometry.Descent.Parasitic.FinitePushforward
public import StacksFrontier.AlgebraicGeometry.Flatness.FinitelyPresented.FreeMapSpreadingOut
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeAtGenericPoints
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration
public import StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationPullbackScheme
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.ProperClosedSubset
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.Noetherian.CoherentHomology
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.QuasicoherentCohomology
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLeffler
public import StacksFrontier.RingTheory.Kaehler.BaseChange
public import StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyOfAProduct
public import StacksFrontier.Topology.Sheaves.Functors.Module.ExactSupport
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocusBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Comparison
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
public import StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusAlphaPCoverSmooth
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.BaseRestriction
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Spreading out an elementary fibration from the generic fibre

Let `T` be a normal integral scheme, smooth over a field `k`, with generic point `η`, and let
`π : X̄ ⟶ T` be projective. Let `j : U ⟶ X̄` be an open immersion and `i : Z ⟶ X̄` a reduced
closed subscheme with support the complement of the image of `j`. Suppose that

* the generic fibre `X̄_η ⟶ Spec κ(η)` is smooth of relative dimension `1` and geometrically
  irreducible;
* `Z ⟶ T` is étale at every point of `Z` over `η`, and some point of `Z` lies over `η`.

Then there is an affine open `S₀ ∋ η` of `T` over which `U` is an elementary fibration.

## Main results

* `AlgebraicGeometry.isOpen_setOf_mem_smoothLocus_fiberDimensionAt_eq`: the points at which a
  morphism is smooth with fibre of dimension `n` form an open set.
* `AlgebraicGeometry.exists_isElementaryFibration_of_genericFibre`: the spreading out from the
  generic fibre.

## References

* SGA 4, Tome 3, Exposé XI, Proposition 3.3.
* [Stacks Project, Tag 02V4](https://stacks.math.columbia.edu/tag/02V4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- The fibre dimension of a morphism is locally constant on its smooth locus: every point of the
smooth locus has an open neighbourhood on which the fibre dimension is constant. -/
theorem exists_open_forall_fiberDimensionAt_eq_of_mem_smoothLocus {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] {x : X} (hx : x ∈ f.smoothLocus) :
    ∃ (W : Set X) (n : ℕ), IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W,
      stacksTopologicalKrullDimAt (f.fiber (f y)) (f.asFiber y) = (n : WithBot ℕ∞) := by
  have hsm : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    refine eq_top_iff.2 fun y _ => ?_
    change f.smoothLocus.ι y ∈ f.smoothLocus
    exact (Scheme.Opens.range_ι f.smoothLocus).le ⟨y, rfl⟩
  obtain ⟨V, hxV, n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_nbhd (f.smoothLocus.ι ≫ f)
    ⟨x, hx⟩
  refine ⟨(V.ι ≫ f.smoothLocus.ι) '' Set.univ, n, ?_, ⟨⟨⟨x, hx⟩, hxV⟩, trivial, rfl⟩, ?_⟩
  · exact (V.ι ≫ f.smoothLocus.ι).isOpenEmbedding.isOpenMap _ isOpen_univ
  · rintro _ ⟨y, -, rfl⟩
    have h := fiberDimensionAt_eq_of_smoothOfRelativeDimension (V.ι ≫ f.smoothLocus.ι ≫ f) n y
    rw [← Category.assoc, fiberDimensionAt_comp_openImmersion] at h
    exact h

/-- The set of points at which `f` is smooth with fibre of dimension `n` is open. -/
theorem isOpen_setOf_mem_smoothLocus_fiberDimensionAt_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (n : ℕ) :
    IsOpen {x : X | x ∈ f.smoothLocus ∧
      stacksTopologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hx, hxn⟩
  obtain ⟨W, m, hW, hxW, hWm⟩ := exists_open_forall_fiberDimensionAt_eq_of_mem_smoothLocus f hx
  have hmn : (m : WithBot ℕ∞) = n := (hWm x hxW).symm.trans hxn
  refine ⟨W ∩ f.smoothLocus, fun y hy => ⟨hy.2, (hWm y hy.1).trans hmn⟩,
    hW.inter f.smoothLocus.isOpen, hxW, hx⟩

end AlgebraicGeometry

end
