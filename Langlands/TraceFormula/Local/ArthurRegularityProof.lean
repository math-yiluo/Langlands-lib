import Langlands.TraceFormula.Local.ArthurRegularityStatement
import Langlands.TraceFormula.Local.SemisimpleJ
import Langlands.Endoscopy.SimultaneousTransfer.DiscriminantLemmas
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.Endoscopy.SimultaneousTransfer.FixedTangent

/-! # Continuity of quotient weights and stability of the equisingular discriminant -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

namespace ArthurRegularity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
  {T : Type} [Fintype T]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- Each Levi weight pulls back to a locally constant function on the ambient group. -/
theorem continuous_weight (X : ArthurData θ τ R a T) {p : rationalPoints M}
    (C : PointCentralizer τ p) (L : leviSpaces R a) : Continuous (X.quotientWeight C L) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun g => X.weight L g)
  unfold ArthurData.weight
  by_cases hL : L.val = a
  · simp only [ite_eq_left hL]
    exact (X.A.isLocallyConstant_arthurWeight volume).continuous
  · simp only [ite_eq_right hL]
    exact ((X.larger L).heights.isLocallyConstant_arthurWeight volume).continuous

section Determinant

variable {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem quotient_det (A : Module.End F V) (K : Submodule F V)
    (h : K = LinearMap.ker (LinearMap.id - A))
    (hK : K ≤ K.comap (LinearMap.id - A)) :
    LinearMap.det (K.mapQ K (LinearMap.id - A) hK) = movingDet A := by
  subst K
  rfl

/-- If a family of displacements kills the original kernel, its determinant on
that fixed quotient controls both the kernel and the absolute discriminant nearby. -/
theorem locally_constant {B : Type*} [TopologicalSpace B] (b : B) (A : B → Module.End F V)
    (hc : ∀ x : V, ∀ l : V →ₗ[F] F, Continuous fun y => l (A y x))
    (hn : movingDet (A b) ≠ 0)
    (h : ∀ y, LinearMap.ker (LinearMap.id - A b) ≤ LinearMap.ker (LinearMap.id - A y)) :
    ∀ᶠ y in 𝓝 b, sqrtMovingDet (A y) = sqrtMovingDet (A b) := by
  let K := LinearMap.ker (LinearMap.id - A b)
  have hK (y : B) : K ≤ K.comap (LinearMap.id - A y) := by
    intro x hx
    change (LinearMap.id - A y : Module.End F V) x ∈ K
    rw [LinearMap.mem_ker.mp (h y hx)]
    exact K.zero_mem
  let D (y : B) := K.mapQ K (LinearMap.id - A y) (hK y)
  have hd : Continuous fun y => LinearMap.det (D y) := by
    let e := Module.finBasis F (V ⧸ K)
    simp_rw [← LinearMap.det_toMatrix e]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    obtain ⟨x, hx⟩ := K.mkQ_surjective (e j)
    simp only [LinearMap.toMatrix_apply, ← hx]
    let l := (e.coord i).comp K.mkQ
    change Continuous fun y => l (x - A y x)
    simp only [map_sub]
    exact continuous_const.sub (hc x l)
  have h0 : LinearMap.det (D b) = movingDet (A b) := quotient_det _ K rfl _
  have hne : LinearMap.det (D b) ≠ 0 := h0 ▸ hn
  filter_upwards [(hd.tendsto b).eventually
      (Weighted.Unramified.eventually_residueNormalizedAbsoluteValue_eq hne),
    (hd.tendsto b).eventually (isOpen_ne.mem_nhds hne)] with y habs hy
  have hinj : Function.Injective (D y) := ((D y).equivOfDetNeZero hy).injective
  have heq : K = LinearMap.ker (LinearMap.id - A y) := by
    refine le_antisymm (h y) ?_
    intro x hx
    rw [← K.ker_mkQ, LinearMap.mem_ker]
    apply hinj
    rw [map_zero]
    change K.mkQ ((LinearMap.id - A y : Module.End F V) x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  unfold sqrtMovingDet
  rw [← quotient_det _ K heq (hK y), ← h0]
  exact congrArg (fun z : ℝ => (Real.sqrt z : ℂ)) habs

end Determinant

set_option maxHeartbeats 900000

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] [MeasurableSpace E]
  [BorelSpace E] in
/-- Central perturbations fix the tangent image of the initial neutral centralizer. -/
theorem ker_le [CharZero F] (X : ArthurData θ τ R a T) (hM : IsConnectedReductive M)
    {s : rationalPoints M} (S : SemisimpleModel θ (X.A.point s)) (hs : X.A.Equisingular S)
    (t : Torus F T) :
    LinearMap.ker (LinearMap.id - adjointDifferential θ (X.A.point s)) ≤
      LinearMap.ker (LinearMap.id - adjointDifferential θ (X.A.point (X.cen t * s))) := by
  let P := X.A.parabolic X.A.base
  have hz : X.cen t ∈ schemeCenterPoints M := by
    rw [show schemeCenterPoints M = Subgroup.center (rationalPoints M) from
      infiniteFieldCenterComparison F M hM]
    exact Subgroup.mem_center_iff.mpr (X.central t)
  have hfix : S.i ≫ (adjointAt θ (X.A.point s)).hom = S.i :=
    (range_le_endomorphismFixedSubgroup_iff _ S.i).mp S.represents.2.le
  obtain ⟨k, hk⟩ := hs
  change k ≫ P.levi ≫ P.incl = identityComponentι S.Z ≫ S.i at hk
  change S.i ≫ (adjointAt θ (P.chart.j s)).hom = S.i at hfix
  have hnew : (identityComponentι S.Z ≫ S.i) ≫
      (adjointAt θ (X.A.point (X.cen t * s))).hom = identityComponentι S.Z ≫ S.i := by
    change (identityComponentι S.Z ≫ S.i) ≫
      (adjointAt θ (P.chart.j (X.cen t * s))).hom = identityComponentι S.Z ≫ S.i
    rw [← hk, Category.assoc, ← P.leviSquare, adjointAt_mul_of_mem_center τ hz,
      P.leviSquare, ← Category.assoc, hk, Category.assoc, hfix]
  rw [fixedTangent G θ (X.A.point s) S.Z S.i S.represents]
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, adjointDifferential,
    ← targetMapLinear_comp_apply, hnew, sub_self]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The discriminant factor is constant on a full neighborhood in the parameter torus. -/
theorem discriminant [CharZero F] (X : ArthurData θ τ R a T) (hM : IsConnectedReductive M)
    {s : rationalPoints M} (S : SemisimpleModel θ (X.A.point s)) (hs : X.A.Equisingular S) :
    ∀ᶠ t in 𝓝 (1 : Torus F T),
      sqrtDiscriminant θ (X.A.point (X.cen t * s)) = sqrtDiscriminant θ (X.A.point s) := by
  let P := X.A.parabolic X.A.base
  have hc : Continuous fun t => X.A.point (X.cen t * s) := by
    change Continuous fun t => P.chart.j (X.cen t * s)
    simp only [P.origin]
    exact (P.chart.i.continuous.comp (X.continuous_cen.mul continuous_const)).mul continuous_const
  let A (t : Torus F T) := adjointDifferential θ (X.A.point (X.cen t * s))
  have h₁ : A 1 = adjointDifferential θ (X.A.point s) := by simp [A]
  have hn : movingDet (A 1) ≠ 0 := by
    rw [h₁]
    exact S.semisimple.movingDet_ne_zero P.reductive P.finiteOrder
  have h := locally_constant 1 A (fun x l => (RegularSlice.continuous_adjoint θ x l).comp hc) hn
    (fun t => by rw [h₁]; exact ker_le X hM S hs t)
  rw [h₁] at h
  exact h

end ArthurRegularity

/-- Regularity of the weights and the equisingular discriminant. -/
theorem arthurRegularity : ArthurRegularityStatement.{u,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ θ τ E _ _ _ _ _ R a T _ X
  refine ⟨fun C L => ?_, fun hM _ S hs => ArthurRegularity.discriminant X hM S hs⟩
  have hc := ArthurRegularity.continuous_weight X C L
  exact ⟨hc, hc.measurable⟩

end Langlands.TraceFormula.Local
