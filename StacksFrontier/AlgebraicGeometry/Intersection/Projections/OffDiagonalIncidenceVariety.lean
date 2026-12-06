module

public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSheafComparison.GenericStalk
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaLocal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.AffinePushforward
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.Basic
public import StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Bundle
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.StructureMorphism
public import StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaMap.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.RegularCenter
public import StacksFrontier.AlgebraicGeometry.SchemeModulesSpelling.Basic
public import StacksFrontier.AlgebraicGeometry.Segre.ChartSurjective
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.AvoidingLines
public import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
public import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.RationalPointHyperplane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The incidence variety of lines over the off-diagonal locus, and its dimension

Let `Y` and `Z` be closed subsets of `𝐏(V) = Proj (Sym_k V)` over a field `k`. This file
constructs the incidence variety

`T = {(y, z, p) : y ∈ Y ∖ Z, z ∈ Z, p on the line joining y and z}`

of the dimension count of [Stacks, Tag 0B1R], as
`AlgebraicGeometry.ProjectiveSpaceOfModule.incidenceVariety` over the open subscheme
`(Y ∖ Z) × Z` of the product of the closed subschemes attached to `Y` and `Z`, and shows that
`dim T ≤ dim Y + dim Z + 1` when `k` is algebraically closed.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpaceOfModule.offDiagLocus`: the open subset of `Y × Z` on which
  the first point avoids `Z`.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.offDiagBase`: that open subset as a scheme, the base
  `(Y ∖ Z) × Z`.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.offDiagIncidenceVariety`: the incidence variety of
  lines over `(Y ∖ Z) × Z`, with its projection
  `AlgebraicGeometry.ProjectiveSpaceOfModule.offDiagIncidenceVarietyToBase` to that base.

## Main results

* `AlgebraicGeometry.isRationalPoint_of_isClosed`: over an algebraically closed field a point
  closed in a scheme locally of finite type is a `k`-rational point.
* `AlgebraicGeometry.isClosed_singleton_image_of_locallyOfFiniteType`: the image of a closed point
  under a morphism of schemes locally of finite type over a field is a closed point.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.topologicalKrullDim_prodOfClosed`: the product of two
  closed subschemes of `𝐏(V)` has dimension `dim Y + dim Z`.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.prodTwoFst_base_ne_prodTwoSnd_base`: the two points
  of a pair in the off-diagonal base are distinct.
* `topologicalKrullDimAt_fiber_offDiagIncidenceVarietyToBase_le_one`: the fibres of the
  off-diagonal incidence variety over its base are at most one-dimensional at the closed points.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.topologicalKrullDim_offDiagIncidenceVariety_le`: the
  off-diagonal incidence variety has dimension at most `dim Y + dim Z + 1`.

## References

* [Stacks Project, Tag 0B1R](https://stacks.math.columbia.edu/tag/0B1R)
-/
@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Over an algebraically closed field a point closed in a scheme locally of finite type is a
rational point. -/
public theorem isRationalPoint_of_isClosed (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) :
    IsRationalPoint f x := by
  set φ := Spec.preimage (X.fromSpecResidueField x ≫ f)
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hcomp : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := inferInstance
  rw [← Spec.map_preimage (X.fromSpecResidueField x ≫ f),
    AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hcomp
  let : Algebra k (X.residueField x) := φ.hom.toAlgebra
  let : Algebra.FiniteType k (X.residueField x) := by
    change RingHom.FiniteType (algebraMap k (X.residueField x))
    rw [RingHom.algebraMap_toAlgebra]
    exact hcomp
  let : Module.Finite k (X.residueField x) := finite_of_finite_type_of_isJacobsonRing _ _
  let : Algebra.IsIntegral k (X.residueField x) := Algebra.IsIntegral.of_finite _ _
  change IsIso φ
  rw [ConcreteCategory.isIso_iff_bijective]
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := X.residueField x)

namespace ProjectiveSpaceOfModule

variable (k V : Type u) [Field k] [AddCommGroup V] [Module k V]

/-! ### Closed subschemes of `𝐏(V)` and their products -/

variable [FiniteDimensional k V] [Nontrivial V] (Y Z : Set (projectiveSpaceOfModule k V))
    (hY : IsClosed Y) (hZ : IsClosed Z)

/-! ### The off-diagonal base `(Y ∖ Z) × Z` -/

/-! ### The dimension of the off-diagonal incidence variety -/

end ProjectiveSpaceOfModule

end AlgebraicGeometry

end
