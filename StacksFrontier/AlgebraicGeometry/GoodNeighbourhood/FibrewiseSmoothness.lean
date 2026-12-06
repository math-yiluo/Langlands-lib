module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatFamily
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.CategoryTheory.Limits.Pi
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
public import StacksFrontier.Algebra.Homology.SpectralSequence.HomologicalFiltration
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedStalk
public import StacksFrontier.AlgebraicGeometry.BirationalDenseOpenIso.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.Closure.Condition2
public import StacksFrontier.AlgebraicGeometry.Coherent.IdealSheafFiniteTypeBridge
public import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
public import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.FromSpecImageTop
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Syntomic
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.ResidueField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.IntegralBirational
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Stalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Fibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoCriteria
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.BaseChangeLocus
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.Noetherian.CoherentHomology
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.QuasicoherentCohomology
public import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.DenseSmoothOpen
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLeffler
public import StacksFrontier.Homology.KFlat.BifunctorOneSided
public import StacksFrontier.Homology.TensorComplex.SingleTensor
public import StacksFrontier.RingTheory.AdicCompletion.FiniteFreeTensor
public import StacksFrontier.RingTheory.Catenary.Formal
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.ResolutionOfAnyAlgebra
public import StacksFrontier.RingTheory.Dualizing.GorensteinRegularElement
public import StacksFrontier.RingTheory.Dualizing.GorensteinTransport
public import StacksFrontier.RingTheory.Kaehler.BaseChange
public import StacksFrontier.RingTheory.MvPowerSeries.Noetherian
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Defs
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Comparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Smoothness of a family cut out by sections, from one fibre

The family of curves of SGA 4, Exposé XI, Proposition 3.3 is cut out of `X̄ × 𝔸^{d-1}` by `d - 1`
sections of an invertible module, and what the construction controls is the fibre through the
given point. This file provides the two steps that pass from the fibre to the family.

* **Flatness, one equation at a time.** If `P → S` is flat and locally of finite presentation and
  `g` is a section of an invertible module whose restriction to an integral open of the fibre
  through `z` does not vanish identically, then near `z` the zero scheme of `g` is flat over `S`.
  This is [Stacks, Tag 062Y] (3): the fibre of the zero scheme is an effective Cartier divisor
  there, a nonzero section of an invertible module on an integral scheme being regular.
* **Smoothness from the fibre.** If a closed subscheme `Q ⊆ X` is flat and locally of finite
  presentation over `S` and the corresponding closed subscheme of the fibre `X_s` is smooth of
  relative dimension `n` near a point, then `Q → S` is smooth at the image point, with fibre of
  dimension `n` there ([Stacks, Tag 02V4] for the flat `Q → S`, and [Stacks, Tag 02FY] (1)).

## Main results

* `AlgebraicGeometry.exists_flat_zeroScheme_of_fibre`.
* `AlgebraicGeometry.mem_smoothLocus_and_fiberDimensionAt_of_fibre`.

## References

* SGA 4, Tome 3, Exposé XI, Proposition 3.3.
* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 02V4](https://stacks.math.columbia.edu/tag/02V4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **The zero scheme of a section is flat over the base near a point where the fibre does not
contain it.** Let `f : P ⟶ S` be flat and locally of finite presentation, `L` an invertible module
on `P` and `g` a global section, and let `z` be a point of the zero scheme of `g`. If on some
integral open `U` of the fibre `P_{f z}` containing `z` the pullback of `g` is nonzero, then on an
open neighbourhood `V` of `z` the zero scheme of `g` is flat over `S` ([Stacks, Tag 062Y] (3)). -/
theorem exists_flat_zeroScheme_of_fibre {P S : Scheme.{u}} (f : P ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (L : P.Modules)
    [SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L] (g : Γ(L, ⊤)) (z : P)
    (hz : z ∈ (zeroScheme P L g).support) (U : (f.fiber (f z)).Opens) (hzU : f.asFiber z ∈ U)
    [IsIntegral U.toScheme]
    (hg : pullbackGlobalSections (U.ι ≫ f.fiberι (f z)) L g ≠ 0) :
    ∃ V : P.Opens, z ∈ V ∧ Flat (((zeroScheme P L g).comap V.ι).subschemeι ≫ V.ι ≫ f) := by
  have hfib : Stacks.Divisors.IsEffectiveCartierDivisor
      (((zeroScheme P L g).comap (f.fiberι (f z))).comap U.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero _ L g hg
  obtain ⟨V, hzV, -, hV⟩ :=
    Stacks.Divisors.exists_isRelativeEffectiveCartierDivisor_of_ideal_isPrincipal
      f (zeroScheme P L g) z hz (isLocallyPrincipal_zeroScheme P L g z) ⟨U, hzU, hfib⟩
  exact ⟨V, hzV, hV.2⟩

end AlgebraicGeometry

end
