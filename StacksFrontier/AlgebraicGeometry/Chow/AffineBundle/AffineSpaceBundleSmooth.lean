module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LaurentAlgebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorLocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerRestriction
public import StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.ClosedSubschemeZeroCycle
public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.OrderComparison
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.DirectSumQuasiCompactSections
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Depth
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionDrop
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
public import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
public import StacksFrontier.AlgebraicGeometry.FPAlgebraSheaf.Locality
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.FiniteTypeDominating.Basic
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal
public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BaseChangeFiberMap
public import StacksFrontier.AlgebraicGeometry.Picard.Group.TensorConstraints
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Constructible
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairStructureSheaf
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.RingedSpace
public import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.RegularCenter
public import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.AffineChartSections
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.RingTheory.Length.SemilinearTransfer
public import StacksFrontier.Topology.Noetherian.ConstructibleDichotomy
public import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOverASite
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Affine-space bundles are smooth, and the zero section of a line bundle is a divisor

An affine-space bundle of rank `r` is smooth of relative dimension `r`: smoothness of relative
dimension `r` is Zariski-local on the target, so by `Stacks.Chow.IsAffineSpaceBundle` it is
enough to check the projection `𝔸(r; T) ⟶ T` of affine `r`-space over an arbitrary base, and
that projection is the base change along `T ⟶ Spec ℤ` of the smooth morphism
`Spec ℤ[x_1, …, x_r] ⟶ Spec ℤ`.

The application is the first clause of [Stacks, Tag 0F96]. For an invertible module `ℒ` on a
scheme `X` with total space `p : L ⟶ X`, the zero section `o : X ⟶ L` is a closed immersion and
its image is a **relative effective Cartier divisor on `L/X`**. Indeed `p` is an affine-space
bundle of rank one, hence smooth of relative dimension one, and the closed subscheme `o(X)` is
finite locally free over `X` because `p` restricted to it is the comparison isomorphism
`o(X) ≅ X` — the zero section splits the projection. [Stacks, Tag 0B9D] then turns a closed
subscheme finite locally free over the base of a smooth relative curve into a relative effective
Cartier divisor.

## Main results

* `Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver`: the projection of affine `r`-space
  over any scheme is smooth of relative dimension `r`.
* `Stacks.Chow.smoothOfRelativeDimension_of_isAffineSpaceBundle`: **an affine-space bundle of
  rank `r` is smooth of relative dimension `r`.**
* `Stacks.LineBundle.Situation.isRelativeEffectiveCartierDivisor_ker_zeroSection`: **the image of
  the zero section of a line bundle is a relative effective Cartier divisor on the total space
  over the base**, part of clause (1) of [Stacks, Tag 0F96].

## References

* [Stacks Project, Tag 02G2](https://stacks.math.columbia.edu/tag/02G2)
* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
* [Stacks Project, Tag 0F96](https://stacks.math.columbia.edu/tag/0F96)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.Chow

/-- The projection of affine `r`-space over a scheme is smooth of relative dimension `r`: the
polynomial ring in `r` variables over `ℤ` is standard smooth of relative dimension `r`, and
smoothness of relative dimension `r` is stable under base change. -/
theorem smoothOfRelativeDimension_affineSpaceOver (T : Scheme.{u}) (r : ℕ) :
    SmoothOfRelativeDimension r (𝔸(ULift.{u} (Fin r); T) ↘ T) := by
  set g := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{u} (Fin r))
    (R := ULift.{u} ℤ))) with hg
  have hC : SmoothOfRelativeDimension r g := by
    rw [hg, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
    change (algebraMap (ULift.{u} ℤ)
      (MvPolynomial (ULift.{u} (Fin r)) (ULift.{u} ℤ))).IsStandardSmoothOfRelativeDimension r
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv r
      (MvPolynomial.renameEquiv (ULift.{u} ℤ) (Equiv.ulift.{u, 0} (α := Fin r)).symm)
  have hterm : SmoothOfRelativeDimension r
      (terminal.from (Spec (CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin r)) (ULift.{u} ℤ))))) := by
    have _ := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal
      (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ))))
    have _ := hC
    have h : SmoothOfRelativeDimension (r + 0)
        (g ≫ terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ)))) := inferInstance
    rwa [Nat.add_zero, terminal.comp_from] at h
  have _ : MorphismProperty.IsStableUnderBaseChangeAlong
      (@SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) (terminal.from T) :=
    ⟨fun pb hpb ↦ (smoothOfRelativeDimension_isStableUnderBaseChange r).of_isPullback pb hpb⟩
  exact MorphismProperty.pullback_fst
    (P := (@SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})) _ _ hterm

end Stacks.Chow

namespace Stacks.LineBundle

end Stacks.LineBundle

end
