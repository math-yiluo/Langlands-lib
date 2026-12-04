import Langlands.Topology.CompactRealAlgebraicTriangulation
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Analysis.Normed.Module.Convex

/-! # Contractible neighborhoods in finite simplicial realizations -/

noncomputable section

open Topology TopologicalSpace Filter

set_option autoImplicit false

namespace AbstractSimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

private def ballInStar (x : K.FiniteRealization) (r : ℝ) : Set (V → ℝ) :=
  {y | y ∈ K.realizationSet ∧ (positiveCoordinates x.val) ⊆ positiveCoordinates y ∧
    y ∈ Metric.ball x.val r}

private theorem starConvex_ballInStar (x : K.FiniteRealization) (r : ℝ) :
    StarConvex ℝ x.val (ballInStar K x r) := by
  intro y hy a b ha hb hab
  rcases hy with ⟨⟨hy₀, hysum, hyface⟩, hyx, hyr⟩
  let z := a • x.val + b • y
  have hz₀ (v : V) : 0 ≤ z v := add_nonneg (mul_nonneg ha (x.2.1 v)) (mul_nonneg hb (hy₀ v))
  have hzsum : (∑ v, z v) = 1 := by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, x.2.2.1, hysum, mul_one, hab]
  have hzy : positiveCoordinates z ⊆ positiveCoordinates y := by
    intro v hv
    by_contra hv'
    have hyv : y v = 0 := le_antisymm (le_of_not_gt fun h => hv' ((mem_positiveCoordinates y v).2 h)) (hy₀ v)
    have hxv : x.val v = 0 := le_antisymm (le_of_not_gt fun h => hv'
      (hyx ((mem_positiveCoordinates x.val v).2 h))) (x.2.1 v)
    simp [z, mem_positiveCoordinates, hyv, hxv] at hv
  have hzx : positiveCoordinates x.val ⊆ positiveCoordinates z := by
    intro v hv
    have hxv := (mem_positiveCoordinates x.val v).1 hv
    have hyv := (mem_positiveCoordinates y v).1 (hyx hv)
    apply (mem_positiveCoordinates z v).2
    change 0 < a * x.val v + b * y v
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by simpa using hab
      simpa [hb'] using hyv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxv) (mul_nonneg hb hyv.le)
  have hzne : (positiveCoordinates z).Nonempty := by
    have hxne := (K.isRelLowerSet_faces x.2.2.2).1
    exact hxne.mono hzx
  have hzr : z ∈ Metric.ball x.val r := by
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hyr)
    have hxr : x.val ∈ Metric.ball x.val r := Metric.mem_ball_self hr
    exact (convex_ball x.val r) hxr hyr ha hb hab
  exact ⟨⟨hz₀, hzsum, K.isRelLowerSet_faces.mem_of_le hyface hzy hzne⟩, hzx, hzr⟩

private def starBall (x : K.FiniteRealization) (r : ℝ) : Set K.FiniteRealization :=
  (K.openStarIntersection (positiveCoordinates x.val) : Set K.FiniteRealization) ∩ Metric.ball x r

private def starBallHomeomorph (x : K.FiniteRealization) (r : ℝ) : starBall K x r ≃ₜ ballInStar K x r where
  toFun y := ⟨y.val.val, y.val.property, fun v hv => (mem_positiveCoordinates _ _).2 (y.2.1 v hv), y.2.2⟩
  invFun y := ⟨⟨y.val, y.2.1⟩, (fun v hv => (mem_positiveCoordinates _ _).1 (y.2.2.1 hv)), y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The finite realization is strongly locally contractible. The neighborhoods are
intersections of the star of the point's support with metric balls at the point. -/
instance : StronglyLocallyContractibleSpace K.FiniteRealization := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro W hW
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  have hx : x ∈ starBall K x r :=
    ⟨fun v hv => (mem_positiveCoordinates x.val v).1 hv, Metric.mem_ball_self hr⟩
  have hopen : IsOpen (starBall K x r) :=
    (K.openStarIntersection (positiveCoordinates x.val)).isOpen.inter Metric.isOpen_ball
  have : ContractibleSpace (ballInStar K x r) := (starConvex_ballInStar K x r).contractibleSpace
    ⟨x.val, x.property, subset_rfl, Metric.mem_ball_self hr⟩
  exact ⟨starBall K x r, hopen.mem_nhds hx, (starBallHomeomorph K x r).contractibleSpace,
    fun _ hy => hball hy.2⟩

end AbstractSimplicialComplex

namespace Langlands.Topology.FiniteTriangulation

variable {X : Type*} [TopologicalSpace X] (T : FiniteTriangulation X)

include T in
/-- The topology of any finitely triangulated space has a basis of contractible neighborhoods. -/
theorem stronglyLocallyContractibleSpace : StronglyLocallyContractibleSpace X :=
  T.homeomorph.symm.isOpenEmbedding.stronglyLocallyContractibleSpace

end Langlands.Topology.FiniteTriangulation
