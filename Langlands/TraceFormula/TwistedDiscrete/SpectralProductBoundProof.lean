import Langlands.TraceFormula.TwistedDiscrete.SpectralProductBoundStatement
import Langlands.Analysis.KernelExpansionLemmas

/-! # Integrating the spectral product estimate and summing the blocks -/

set_option autoImplicit false

open MeasureTheory
open Langlands.Analysis.OperatorIdeals.KernelDiagonal

namespace Langlands.TraceFormula.TwistedDiscrete

/-- Reserve `p` powers for decay in the block parameter and use the other
powers to insert the one-dimensional weights. -/
private lemma spectral_majorant {m p k : ℕ} {N : Fin m → ℕ} {C D d u : ℝ}
    {g : Fin m → ℝ → ℝ} {x : Fin m → ℝ} (hC : 0 < C) (hD : 1 ≤ D) (hd : 0 ≤ d)
    (hk : p + (∑ i, N i) ≤ k) (hu : D + ‖x‖ ^ 2 ≤ C * u) (hg : ∀ i t, 0 ≤ g i t) :
    d / u ^ k * ∏ i, g i (x i) ≤
      (2 * C) ^ k * d / D ^ p * ∏ i, g i (x i) / (1 + |x i|) ^ N i := by
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hu' : 0 < u := (mul_pos_iff_of_pos_left hC).mp
    (lt_of_lt_of_le (by positivity) hu)
  have hbase : D ≤ 2 * C * u := by linarith only [hD, hu, sq_nonneg ‖x‖]
  have hcoord (i : Fin m) : 1 + |x i| ≤ 2 * C * u := by
    have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith only [hxi, hD, hu, sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖]
  have hw : D ^ p * (∏ i, (1 + |x i|) ^ N i) ≤ (2 * C) ^ k * u ^ k := by
    calc
      _ ≤ (2 * C * u) ^ p * ∏ i, (2 * C * u) ^ N i := by
        refine mul_le_mul (pow_le_pow_left₀ hD'.le hbase p) ?_
          (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (by positivity) (hcoord i) _)
      _ = (2 * C * u) ^ (p + ∑ i, N i) := by rw [Finset.prod_pow_eq_pow_sum, pow_add]
      _ ≤ (2 * C * u) ^ k := pow_le_pow_right₀ (hD.trans hbase) hk
      _ = _ := mul_pow _ _ _
  have hprod : 0 < ∏ i, (1 + |x i|) ^ N i := Finset.prod_pos fun _ _ => by positivity
  rw [Finset.prod_div_distrib, ← mul_div_mul_comm, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hw (mul_nonneg hd
    (Finset.prod_nonneg fun i _ => hg i (x i)))).trans_eq (by ac_rfl)

/-- The integrated spectral product estimate and absolute convergence over the blocks. -/
theorem spectralProductBound : SpectralProductBoundStatement := by
  intro J _ E _ _ _ m a k N b C B D d u g f hC _hB hD hd hk hcount hu hg hint hbound hf hdom
  have block (j : J) : Integrable (f j) ∧
      (∫ x, ‖f j x‖) ≤ (2 * C) ^ k * (∏ i, B i) * (d j / D j ^ a) := by
    let h (i : Fin m) (t : ℝ) := g j i t / (1 + |t|) ^ N i
    let A := (2 * C) ^ k * d j / D j ^ (a + ∑ i, b i)
    have hDj : 0 < D j := zero_lt_one.trans_le (hD j)
    have hA : 0 ≤ A := div_nonneg (mul_nonneg (by positivity) (hd j)) (by positivity)
    have hprod : Integrable (fun x : Fin m → ℝ => ∏ i, h i (x i)) :=
      Integrable.fintype_prod (f := h) (μ := fun _ => volume) (hint j)
    have hmajor : ∀ᵐ x ∂volume, ‖f j x‖ ≤ A * ∏ i, h i (x i) := by
      filter_upwards [hdom j] with x hx
      exact hx.trans (spectral_majorant hC (hD j) (hd j) hk (hu j x) (hg j))
    have hfj := (hprod.const_mul A).mono' (hf j) hmajor
    refine ⟨hfj, (integral_mono_ae hfj.norm (hprod.const_mul A) hmajor).trans ?_⟩
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) h]
    calc
      _ ≤ A * ∏ i, B i * D j ^ b i := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ (fun i _ => hbound j i)) hA
        exact fun i _ => integral_nonneg fun t => div_nonneg (hg j i t) (by positivity)
      _ = _ := by
        dsimp only [A]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
        field_simp
  have hi (j : J) := (block j).1
  have hs : Summable (fun j => ∫ x, ‖f j x‖) :=
    (hcount.mul_left ((2 * C) ^ k * ∏ i, B i)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => (block j).2)
  refine ⟨block, hs, ae_summable_norm_of_summable_integral_norm hi hs, ?_,
    hasSum_integral_of_summable_integral_norm hi hs⟩
  apply integrable_tsum_of_summable_integral_norm (f := fun j x => ‖f j x‖) (fun j => (hi j).norm)
  simpa only [norm_norm] using hs

end Langlands.TraceFormula.TwistedDiscrete
