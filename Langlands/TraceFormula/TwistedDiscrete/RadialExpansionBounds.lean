import Langlands.TraceFormula.TwistedDiscrete.RadialExpansionEquation
import Langlands.Analysis.SquareIntegrableExponentialPolynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Rate bounds from square integrability on opposite rays -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter MeasureTheory
open Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

local notation "μ₊" => (volume.restrict (Set.Ici 0) : Measure ℝ)

/-- A square-integrable forward ray and a square-integrable exponentially
weighted backward ray. -/
def HasRadialL2Bound (d : ℝ) (u : ℝ → ℂ) : Prop :=
  MemLp u 2 μ₊ ∧ MemLp (fun t : ℝ => Complex.exp (-(t : ℂ) * d) * u (-t)) 2 μ₊

/-- The exponent in a backward growth estimate can be enlarged by any positive amount.
The multiplicative constant may depend on the function. -/
theorem HasRadialL2Bound.of_growth {u : ℝ → ℂ} (hc : Continuous u) (hf : MemLp u 2 μ₊)
    {b d : ℝ} (hd : b < d) {C : ℝ} (h : ∀ t : ℝ, 0 ≤ t → ‖u (-t)‖ ≤ C * Real.exp (b * t)) :
    HasRadialL2Bound d u := by
  let v (t : ℝ) := Complex.exp (-(t : ℂ) * d) * u (-t)
  have hv : Continuous v := by unfold v; fun_prop
  have hi : Integrable (fun t => Real.exp ((2 * (b - d)) * t)) μ₊ :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by linarith) 0)
  refine ⟨hf, (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr ?_⟩
  refine (hi.const_mul (C ^ 2)).mono_nonneg (hv.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => sq_nonneg _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  change ‖v t‖ ^ 2 ≤ C ^ 2 * Real.exp (2 * (b - d) * t)
  calc
    _ ≤ (Real.exp (-t * d) * (C * Real.exp (b * t))) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold v
      rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le
    _ = _ := by
      rw [show 2 * (b - d) * t = (-t * d + b * t) + (-t * d + b * t) by ring,
        Real.exp_add, Real.exp_add]
      ring

variable {J : Type*} [Fintype J] {r : J → ℂ} {N : J → ℕ} {d : ℝ}

/-- The supported rates for a pair of opposing ray estimates. -/
def radialStrip (r : J → ℂ) (d : ℝ) : Finset J :=
  Finset.univ.filter fun j => 0 < (r j).re ∧ (r j).re < d

theorem mem_radialStrip {j : J} : j ∈ radialStrip r d ↔ 0 < (r j).re ∧ (r j).re < d := by
  simp [radialStrip]

private theorem weighted_reverse (p : J → ℂ[X]) :
    (fun t : ℝ => Complex.exp (-(t : ℂ) * d) * expPolynomial Finset.univ (-r) p (-t)) =
    expPolynomial Finset.univ (fun j => r j - (d : ℂ)) (fun j => (p j).comp (-X)) := by
  funext t
  unfold expPolynomial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_comp, eval_neg, eval_X, Complex.ofReal_neg, Pi.neg_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Distinct rates outside the open strip have zero coefficient polynomial. -/
theorem HasRadialL2Bound.zero_outside (hr : Function.Injective r) {b : J → ℕ → ℂ}
    (h : HasRadialL2Bound d (radialExpansion r N b)) {j : J} (hj : j ∉ radialStrip r d) :
    radialPolynomial (N j) (b j) = 0 := by
  rw [radialExpansion_eq] at h
  obtain ⟨hf, hb⟩ := h
  rw [weighted_reverse] at hb
  by_cases hpos : 0 < (r j).re
  · have hge : d ≤ (r j).re := le_of_not_gt fun hl => hj (mem_radialStrip.mpr ⟨hpos, hl⟩)
    apply comp_neg_X_eq_zero_iff.mp
    exact squareIntegrableExponentialPolynomial Finset.univ (fun k => r k - (d : ℂ))
      (fun i _ l _ hil => hr (sub_left_inj.mp hil)) _ hb j (Finset.mem_univ _)
      (by rw [Complex.sub_re, Complex.ofReal_re]; exact sub_nonneg.mpr hge)
  · exact squareIntegrableExponentialPolynomial Finset.univ (-r)
      (fun i _ l _ hil => hr (neg_injective hil)) _ hf j (Finset.mem_univ _)
      (by rw [Pi.neg_apply, Complex.neg_re]; exact neg_nonneg.mpr (le_of_not_gt hpos))

/-- All the values of the expansion can be computed using just its rates in the strip. -/
theorem HasRadialL2Bound.restrict (hr : Function.Injective r) {b : J → ℕ → ℂ}
    (h : HasRadialL2Bound d (radialExpansion r N b)) (t : ℝ) :
    radialExpansion r N b t = radialExpansion (fun j : radialStrip r d => r j)
      (fun j => N j) (fun j => b j) t := by
  rw [radialExpansion_eq, radialExpansion_eq]
  let f (j : J) := Complex.exp (t * (-r j)) * (radialPolynomial (N j) (b j)).eval (t : ℂ)
  change ∑ j, f j = ∑ j : radialStrip r d, f j
  rw [Finset.sum_coe_sort (radialStrip r d) f]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  simp [f, h.zero_outside hr hj]

section Boundary

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]

private theorem forward_ae {u : ℝ → Y → ℂ}
    (h : MemLp (fun z : ℝ × Y => u z.1 z.2) 2 (μ₊.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun t => u t y) 2 μ₊ := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [h.aestronglyMeasurable.prodMk_right, hi.prod_left_ae] with y hy hy'
  exact (memLp_two_iff_integrable_sq_norm hy).mpr hy'

/-- Product estimates give the two ray estimates for almost every boundary point. -/
theorem HasRadialL2Bound.ae_of_prod {u : ℝ → Y → ℂ}
    (hf : MemLp (fun z : ℝ × Y => u z.1 z.2) 2 (μ₊.prod ν))
    (hb : MemLp (fun z : ℝ × Y => Complex.exp (-(z.1 : ℂ) * d) * u (-z.1) z.2) 2 (μ₊.prod ν)) :
    ∀ᵐ y ∂ν, HasRadialL2Bound d (fun t => u t y) := by
  filter_upwards [forward_ae (u := u) hf,
    forward_ae (u := fun t y => Complex.exp (-(t : ℂ) * d) * u (-t) y) hb] with y hy hy'
  exact ⟨hy, hy'⟩

/-- A single finite subset suffices for all times almost everywhere on the boundary.
Only the growth exponent must be uniform in the backward estimate. -/
theorem radialExpansion.restrict_ae_of_growth (hr : Function.Injective r) (c : J → ℕ → Y → ℂ)
    (hf : MemLp (fun z : ℝ × Y => radialExpansion r N (fun j k => c j k z.2) z.1) 2 (μ₊.prod ν))
    {b : ℝ} (hd : b < d) (hb : ∀ᵐ y ∂ν, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖radialExpansion r N (fun j k => c j k y) (-t)‖ ≤ C * Real.exp (b * t)) :
    ∀ᵐ y ∂ν, ∀ t, radialExpansion r N (fun j k => c j k y) t =
      radialExpansion (fun j : radialStrip r d => r j) (fun j => N j) (fun j k => c j k y) t := by
  filter_upwards [forward_ae (u := fun t y => radialExpansion r N (fun j k => c j k y) t) hf, hb]
    with y hy hy'
  obtain ⟨C, hC⟩ := hy'
  have hc : Continuous (radialExpansion r N (fun j k => c j k y)) := by
    unfold radialExpansion
    fun_prop
  exact (HasRadialL2Bound.of_growth hc hy hd hC).restrict hr

end Boundary
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
