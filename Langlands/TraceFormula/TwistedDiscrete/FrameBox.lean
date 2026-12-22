import Langlands.Geometry.Manifold.LieGroupChartHaarBound
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Haar volume inside products of short curves -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology NNReal ENNReal
open Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {H : Type*} [Group H] {n : ℕ}

/-- Product in index order, with an independent parameter on each curve. -/
def frameProduct (c : Fin n → ℝ → H) (t : Fin n → ℝ) : H :=
  ((List.finRange n).map fun i => c i (t i)).prod

/-- Image of a closed parameter box, allowing redundant directions. -/
def frameBox (c : Fin n → ℝ → H) (r : ℝ) : Set H :=
  frameProduct c '' closedBall 0 r

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
  {c : Fin n → ℝ → H}
local notation "I₀" => 𝓘(ℝ, E)
local notation "P" => Fin n → ℝ

theorem contMDiff_frameProduct (hc : ∀ i, ContMDiff 𝓘(ℝ) I₀ ∞ (c i)) :
    ContMDiff 𝓘(ℝ, P) I₀ ∞ (frameProduct c) := by
  suffices ∀ l : List (Fin n), ContMDiff 𝓘(ℝ, P) I₀ ∞
      (fun t : P => (l.map fun i => c i (t i)).prod) from this _
  intro l
  induction l with
  | nil => exact contMDiff_const
  | cons i l ih =>
    exact ((hc i).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contMDiff).mul ih

theorem isCompact_frameBox (hc : ∀ i, ContMDiff 𝓘(ℝ) I₀ ∞ (c i)) (r : ℝ) :
    IsCompact (frameBox c r) :=
  (isCompact_closedBall _ _).image (contMDiff_frameProduct hc).continuous

omit [TopologicalSpace H] in
private theorem frameProduct_zero (h0 : ∀ i, c i 0 = 1) : frameProduct c 0 = 1 := by
  simp [frameProduct, h0]

omit [TopologicalSpace H] in
private theorem frameProduct_single (h0 : ∀ i, c i 0 = 1) (i : Fin n) (s : ℝ) :
    frameProduct c (Pi.single i s) = c i s := by
  unfold frameProduct
  rw [List.prod_map_eq_pow_single i _ (fun j hj _ => by simp [Pi.single_eq_of_ne hj, h0])]
  simp

/-- On a coordinate line the product reduces to the given curve. -/
private theorem frameProduct_surjective (hc : ∀ i, ContMDiff 𝓘(ℝ) I₀ ∞ (c i))
    (h0 : ∀ i, c i 0 = 1) (X : Fin n → E)
    (hX : ∀ i, (mfderiv 𝓘(ℝ) I₀ (c i) 0 (1 : ℝ) : E) = X i)
    (hs : Submodule.span ℝ (Set.range X) = ⊤) :
    let e := extChartAt I₀ (1 : H)
    Function.Surjective (fderiv ℝ (e ∘ frameProduct c) 0) := by
  intro e
  have hφ : ContDiffAt ℝ ∞ (e ∘ frameProduct c) 0 := by
    have h := (contMDiffAt_iff_target.mp (contMDiff_frameProduct hc 0)).2
    rw [frameProduct_zero h0] at h
    exact h.contDiffAt
  let A := fderiv ℝ (e ∘ frameProduct c) 0
  suffices ⊤ ≤ LinearMap.range A.toLinearMap from LinearMap.range_eq_top.mp (top_unique this)
  rw [← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  let v : P := Pi.single i 1
  refine ⟨v, ?_⟩
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have ha : HasFDerivAt (e ∘ frameProduct c) A ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (hφ.differentiableAt (by simp)).hasFDerivAt
  have he : (e ∘ frameProduct c) ∘ (fun t : ℝ => t • v) = e ∘ c i := by
    funext t
    have ht : t • v = Pi.single i t := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [v]
      · simp [v, Pi.single_eq_of_ne hj]
    simp only [Function.comp_apply, ht, frameProduct_single h0]
  have hd := ha.comp_hasDerivAt (0 : ℝ) hv
  rw [he] at hd
  have h := hX i
  rw [((hc i 0).mdifferentiableAt (by simp)).mfderiv_abuse] at h
  simp only [writtenInExtChartAt, h0, extChartAt_model_space_eq_id, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id] at h
  exact hd.deriv.symm.trans h

private theorem surj_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (P) → F} (hf : ContDiffAt ℝ ∞ f 0) (hs : Function.Surjective (fderiv ℝ f 0))
    {W : Set (P)} (hW : W ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r →
      closedBall (0 : P) ε ⊆ W ∧ closedBall (f 0) (a * ε) ⊆ f '' closedBall 0 ε := by
  let A := fderiv ℝ f 0
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let B := A.nonlinearRightInverseOfSurjective hA
  have hB : 0 < B.nnnorm := A.nonlinearRightInverseOfSurjective_nnnorm_pos hA
  let k : ℝ≥0 := B.nnnorm⁻¹ / 2
  have hk : 0 < k := by simp [k, hB]
  obtain ⟨S, hS, h⟩ := (hf.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds (Or.inr hk)
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hS)
  have ha : 0 < (B.nnnorm : ℝ)⁻¹ - k := by
    have hp : 0 < (B.nnnorm : ℝ)⁻¹ := inv_pos.mpr hB
    simp only [k, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat]
    linarith
  refine ⟨r/2, half_pos hr, _, ha, fun ε hε he => ?_⟩
  have hm := (closedBall_subset_ball (he.trans_lt (half_lt_self hr))).trans hrS
  exact ⟨hm.trans inter_subset_left,
    h.surjOn_closedBall_of_nonlinearRightInverse B hε.le (hm.trans inter_subset_right)⟩

variable [FiniteDimensional ℝ E] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
local notation "D" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A full family of smooth curves gives product boxes whose interiors contain
compact sets with volume at least a constant times the radius to the dimension.
The upper bound on the scale may be prescribed in advance. -/
theorem exists_frameBox_mass (μ : Measure H) [μ.IsHaarMeasure]
    (hc : ∀ i, ContMDiff 𝓘(ℝ) I₀ ∞ (c i)) (h0 : ∀ i, c i 0 = 1) (X : Fin n → E)
    (hX : ∀ i, (mfderiv 𝓘(ℝ) I₀ (c i) 0 (1 : ℝ) : E) = X i)
    (hs : Submodule.span ℝ (Set.range X) = ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ K : Set H, IsCompact K ∧ K ⊆ interior (frameBox c (ε * t)) ∧
        C * t ^ Module.finrank ℝ E ≤ μ.real K := by
  let L : E ≃L[ℝ] D := toEuclidean
  let e := extChartAt I₀ (1 : H)
  let ψ := e.symm ∘ L.symm
  let x₀ := L (e 1)
  let f := L ∘ (e ∘ frameProduct c)
  have hf : ContDiffAt ℝ ∞ (e ∘ frameProduct c) 0 := by
    have h := (contMDiffAt_iff_target.mp (contMDiff_frameProduct hc 0)).2
    rw [frameProduct_zero h0] at h
    exact h.contDiffAt
  have hfs : Function.Surjective (fderiv ℝ f 0) := by
    rw [show f = L ∘ (e ∘ frameProduct c) from rfl,
      fderiv_comp _ L.differentiable.differentiableAt (hf.differentiableAt (by simp)),
      L.fderiv]
    exact L.surjective.comp (frameProduct_surjective hc h0 X hX hs)
  have hW : frameProduct c ⁻¹' e.source ∈ 𝓝 0 :=
    (contMDiff_frameProduct hc).continuous.continuousAt.preimage_mem_nhds
      (by rw [frameProduct_zero h0]; exact extChartAt_source_mem_nhds _)
  obtain ⟨s, hs₀, a, ha, hsur⟩ := surj_ball (L.contDiff.contDiffAt.comp _ hf) hfs hW
  obtain ⟨R, hR, hRS, b, hb, hdom⟩ := exists_chartVolume_le_smul_haar (E := E) μ
  have hψ : ContinuousOn ψ (closedBall x₀ R) :=
    (continuousOn_extChartAt_symm (I := I₀) (1 : H)).comp L.symm.continuous.continuousOn hRS
  let ε := min r s
  have hε := lt_min hr hs₀
  let u := min R (a * ε / 2)
  have hu : 0 < u := lt_min hR (half_pos (mul_pos ha hε))
  let V := volume.real (ball (0 : D) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    (measure_ball_lt_top.ne)
  let m := Module.finrank ℝ E
  refine ⟨ε, hε, min_le_left _ _, u ^ m * V / (b.toReal + 1), by positivity, fun t ht ht₁ => ?_⟩
  let A := closedBall x₀ (u * t)
  have hA : A ⊆ closedBall x₀ R := closedBall_subset_closedBall
    ((mul_le_of_le_one_right hu.le ht₁).trans (min_le_left _ _))
  let K := ψ '' A
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hψ.mono hA)
  refine ⟨K, hK, ?_, ?_⟩
  · obtain ⟨hw, hcov⟩ := hsur (ε * t) (mul_pos hε ht)
      ((mul_le_of_le_one_right hε.le ht₁).trans (min_le_right _ _))
    have hf0 : f 0 = x₀ := by simp [f, x₀, frameProduct_zero h0]
    change closedBall (f 0) _ ⊆ f '' _ at hcov
    rw [hf0, ← mul_assoc] at hcov
    rintro _ ⟨x, hx, rfl⟩
    have hxt : L.symm x ∈ e.target := hRS (hA hx)
    have hsrc : ψ x ∈ e.source := e.map_target hxt
    have he : ContinuousAt (L ∘ e) (ψ x) := L.continuous.continuousAt.comp
      ((continuousOn_extChartAt (I := I₀) (1 : H)).continuousAt
        ((isOpen_extChartAt_source _).mem_nhds hsrc))
    have hx' : (L ∘ e) (ψ x) ∈ ball x₀ (a * ε * t) := by
      change L (e (e.symm (L.symm x))) ∈ _
      rw [e.right_inv hxt, L.apply_symm_apply]
      exact closedBall_subset_ball (mul_lt_mul_of_pos_right
        ((min_le_right _ _).trans_lt (half_lt_self (mul_pos ha hε))) ht) hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isOpen_extChartAt_source _).mem_nhds hsrc,
      he.preimage_mem_nhds (isOpen_ball.mem_nhds hx')] with y hy hy'
    obtain ⟨z, hz, heq⟩ := hcov (ball_subset_closedBall hy')
    exact ⟨z, hz, e.injOn (hw hz) hy (L.injective heq)⟩
  · let ν := (volume : Measure D).restrict (closedBall x₀ R)
    have hψm : AEMeasurable ψ ν := hψ.aemeasurable measurableSet_closedBall
    have hle : volume A ≤ b * μ K := by
      have hv : ν A = volume A := Measure.restrict_eq_self volume hA
      rw [← hv]
      exact (Measure.le_map_apply_image hψm A).trans (hdom K)
    have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hb hK.measure_lt_top.ne) hle
    rw [ENNReal.toReal_mul] at hl
    change volume.real (closedBall x₀ (u * t)) ≤ b.toReal * μ.real K at hl
    rw [Measure.addHaar_real_closedBall volume _ (mul_pos hu ht).le, finrank_euclideanSpace,
      Fintype.card_fin, mul_pow] at hl
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < b.toReal + 1)]
    calc
      _ = u ^ m * t ^ m * V := by ring
      _ ≤ b.toReal * μ.real K := hl
      _ ≤ μ.real K * (b.toReal + 1) := by nlinarith [measureReal_nonneg (μ := μ) (s := K)]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
