import Langlands.TraceFormula.Ordinary.SectionCoefficients

/-! # Polynomial growth of the local weights from weak bounds -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical InnerProductSpace lp

namespace Langlands.TraceFormula.Ordinary

universe v w

/-- Polynomial growth in the norm of a parameter. -/
def PolynomialBound {X Y E : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup E]
    (p : X → Y) (f : X → E) : Prop :=
  ∃ (d : ℕ) (c : ℝ), ∀ x, ‖f x‖ ≤ c * (1 + ‖p x‖) ^ d

namespace PolynomialBound

variable {X Y E F : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {p : X → Y}

/-- A Baire category argument gives a common degree even if the degree
of the bound on each orbit depends on the vector. -/
theorem uniform {U : X → E →L[ℂ] F} (h : ∀ v, PolynomialBound p (fun x => U x v)) :
    PolynomialBound p U := by
  let S : ℕ × ℕ → Set E := fun n => ⋂ x, {v | ‖U x v‖ ≤ n.2 * (1 + ‖p x‖) ^ n.1}
  have hc (n) : IsClosed (S n) := isClosed_iInter fun x =>
    isClosed_le (U x).continuous.norm continuous_const
  have hu : ⋃ n, S n = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ?_
    obtain ⟨d, c, hvc⟩ := h v
    obtain ⟨m, hm⟩ := exists_nat_ge c
    exact Set.mem_iUnion.mpr ⟨(d,m), Set.mem_iInter.mpr fun x =>
      (hvc x).trans (mul_le_mul_of_nonneg_right hm (by positivity))⟩
  obtain ⟨n, v, hv⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  have hr' : 0 < r / 2 := by positivity
  refine ⟨n.1, (2 * n.2) / (r / 2), fun x => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  have hmem : v + ((r / 2 : ℝ) : ℂ) • y ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr'.le, hy, mul_one]
    linarith
  have h₁ := Set.mem_iInter.mp (show v + ((r / 2 : ℝ) : ℂ) • y ∈
    ⋂ z, {w | ‖U z w‖ ≤ n.2 * (1 + ‖p z‖) ^ n.1} from hb hmem) x
  have h₂ := Set.mem_iInter.mp (show v ∈ ⋂ z, {w | ‖U z w‖ ≤ n.2 * (1 + ‖p z‖) ^ n.1} from
    interior_subset hv) x
  have hsub := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [map_add, map_smul, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr'.le] at hsub
  rw [div_mul_eq_mul_div, le_div_iff₀ hr']
  linarith only [hsub]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- It suffices to bound each scalar matrix coefficient on the whole
Hilbert space. Neither degree nor constant needs to be uniform in advance. -/
theorem of_matrix {U : X → J →L[ℂ] J}
    (h : ∀ v w, PolynomialBound p (fun x => ⟪v, U x w⟫_ℂ)) : PolynomialBound p U := by
  apply uniform
  intro w
  have h' : PolynomialBound p (fun x => innerSL ℂ (U x w)) := by
    apply uniform
    intro v
    simpa only [PolynomialBound, innerSL_apply_apply, norm_inner_symm (U _ w) v] using h v w
  simpa only [PolynomialBound, innerSL_apply_norm] using h'

end PolynomialBound

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M K : S.Levi} {A : SectionFamily.{v,w} C N}
  {W : A.LocalWeights} {i : M ≤ K} {k : K ≤ N} {σ : C.Spherical M}

/-- Use the basis coordinates to compare the weights on different fibres. -/
theorem MeasurableBasis.growth (T : MeasurableBasis W i k σ) (D : OutsideData C)
    (hw : ∀ a b : ℓ²(T.Index, ℂ), PolynomialBound (D.parameter (i.trans k)) (fun η =>
      ⟪(T.basis η).repr.symm a, W M (i.trans k) i k σ η ((T.basis η).repr.symm b)⟫_ℂ)) :
    ∃ (d : ℕ) (c : ℝ), ∀ η, ‖W M (i.trans k) i k σ η‖ ≤
      c * (1 + ‖D.parameter (i.trans k) η‖) ^ d := by
  let U := fun η => isometryConj (T.basis η).repr (W M (i.trans k) i k σ η)
  have hu : PolynomialBound (D.parameter (i.trans k)) U := by
    apply PolynomialBound.of_matrix
    intro a b
    have he (η) : ⟪a, U η b⟫_ℂ =
        ⟪(T.basis η).repr.symm a, W M (i.trans k) i k σ η ((T.basis η).repr.symm b)⟫_ℂ := by
      rw [← (T.basis η).repr.inner_map_map]
      simp [U, isometryConj]
    simp_rw [he]
    exact hw a b
  obtain ⟨d, c, hc⟩ := hu
  refine ⟨d, c, fun η => le_trans ?_ (hc η)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  have hy := (U η).le_opNorm ((T.basis η).repr y)
  simpa only [U, isometryConj_apply, LinearIsometryEquiv.norm_map] using hy

end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
