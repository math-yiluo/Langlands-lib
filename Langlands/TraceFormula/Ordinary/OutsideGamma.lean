import Langlands.TraceFormula.Ordinary.OutsideDepletion
import Langlands.LocalFactor.ArchimedeanAttachment
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Finite order of the reciprocal archimedean Gamma factors -/

noncomputable section
set_option autoImplicit false
open Filter Finset
open Langlands.LocalFactor.Archimedean
open scoped Topology Real

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.EntireOfFiniteOrder

private theorem factor_bound (z : ℂ) : ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _), ← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private theorem seq_eq (z : ℂ) (n : ℕ) :
    (Complex.GammaSeq z n)⁻¹ = z * ((n : ℂ) ^ z)⁻¹ *
      ∏ i ∈ range n, (1 + z * ((↑(i + 1) : ℂ))⁻¹) := by
  have he : (∏ i ∈ range n, (z + (↑(i + 1) : ℂ))) =
      (n.factorial : ℂ) * ∏ i ∈ range n, (1 + z * (↑(i + 1) : ℂ)⁻¹) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hi : (↑(i + 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp
    ring
  rw [Complex.GammaSeq, inv_div, prod_range_succ', Nat.cast_zero, add_zero, he,
    div_eq_mul_inv, mul_inv]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

private theorem factor_bound_nat (z : ℂ) (i : ℕ) :
    ‖1 + z * (↑(i + 1) : ℂ)⁻¹‖ ≤
      Real.exp (z.re * (↑(i + 1) : ℝ)⁻¹ + ‖z‖ ^ 2 * (1 / (↑(i + 1) : ℝ) ^ 2)) := by
  refine (factor_bound _).trans_eq ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, norm_mul, Complex.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, one_div]

/-- Uniform majorant for the reciprocal Euler approximants and their limit. -/
def reciprocalGammaBound (z : ℂ) : ℝ :=
  Real.exp ((2 + ∑' i : ℕ, (1 : ℝ) / (↑(i + 1) : ℝ) ^ 2) * (1 + ‖z‖) ^ 2)

private theorem seq_bound (z : ℂ) (n : ℕ) (hn : 0 < n) :
    ‖(Complex.GammaSeq z n)⁻¹‖ ≤ reciprocalGammaBound z := by
  unfold reciprocalGammaBound
  let u := fun i : ℕ => (1 : ℝ) / (↑(i + 1) : ℝ) ^ 2
  have hu : Summable u := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun i : ℕ => i + 1) from fun _ _ h => Nat.succ.inj h)
  have hsum := hu.sum_le_tsum (range n) (fun i _ => by dsimp [u]; positivity)
  have hH : (harmonic n : ℝ) = ∑ i ∈ range n, (↑(i + 1) : ℝ)⁻¹ := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hlo : 0 ≤ (harmonic n : ℝ) - Real.log n := sub_nonneg.mpr
    ((Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.le_succ n))).trans
      (log_add_one_le_harmonic n))
  have hhi : (harmonic n : ℝ) - Real.log n ≤ 1 := by linarith [harmonic_le_one_add_log n]
  have hz : ‖z‖ ≤ Real.exp ‖z‖ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [seq_eq, norm_mul, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos hn,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), ← Real.exp_neg, norm_prod]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le)
    (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => factor_bound_nat z i))
      (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    sum_add_distrib, ← Finset.mul_sum, ← hH, ← Finset.mul_sum]
  have hs : 0 ≤ ∑' i, u i := tsum_nonneg fun i => by dsimp [u]; positivity
  have hre : z.re * ((harmonic n : ℝ) - Real.log n) ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm z) hlo).trans
      (mul_le_of_le_one_right (norm_nonneg _) hhi)
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg ‖z‖)
  dsimp only [u] at hs hmul
  nlinarith [norm_nonneg z, mul_nonneg hs (norm_nonneg z)]

theorem norm_invGamma_le (z : ℂ) : ‖(Complex.Gamma z)⁻¹‖ ≤ reciprocalGammaBound z := by
  by_cases h : Complex.Gamma z = 0
  · rw [h, inv_zero, norm_zero]
    exact (Real.exp_pos _).le
  exact le_of_tendsto ((Complex.GammaSeq_tendsto_Gamma z).inv₀ h).norm
    ((eventually_gt_atTop 0).mono (seq_bound z))

theorem invGamma : EntireOfFiniteOrder (fun z : ℂ => (Complex.Gamma z)⁻¹) :=
  ⟨fun z _ => Complex.differentiable_one_div_Gamma.analyticAt z,
    2 + ∑' i : ℕ, (1 : ℝ) / (↑(i + 1) : ℝ) ^ 2, 2, by positivity, norm_invGamma_le⟩

theorem cpow_affine {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    EntireOfFiniteOrder (fun z : ℂ => c ^ (a + b * z)) := by
  have he : (fun z : ℂ => c ^ (a + b * z)) = fun z =>
      Complex.exp (Complex.log c * a + Complex.log c * b * z) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero hc, mul_add, mul_assoc]
  rw [he]
  exact exponential.affine _ _

theorem invGammaReal : EntireOfFiniteOrder (fun z : ℂ => (Complex.Gammaℝ z)⁻¹) := by
  have h := (cpow_affine (c := (π : ℂ)) (by exact_mod_cast Real.pi_ne_zero) 0 (2⁻¹)).mul
    (invGamma.affine 0 (2⁻¹))
  simpa only [Complex.Gammaℝ, mul_inv, mul_neg, Complex.cpow_neg, inv_inv,
    zero_add, div_eq_inv_mul] using h

theorem invGammaComplex : EntireOfFiniteOrder (fun z : ℂ => (Complex.Gammaℂ z)⁻¹) := by
  have h := ((const 2⁻¹).mul (cpow_affine (c := 2 * (π : ℂ))
    (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) 0 1)).mul invGamma
  simpa only [Complex.Gammaℂ, mul_inv, Complex.cpow_neg, inv_inv, zero_add, one_mul] using h

theorem translate {f : ℂ → ℂ} (hf : EntireOfFiniteOrder f) (a : ℂ) :
    EntireOfFiniteOrder (fun z => f (z + a)) := by
  simpa only [one_mul, add_comm a] using hf.affine a 1

theorem gammaBlock (b : GammaBlock) : EntireOfFiniteOrder b.factor.denominator := by
  cases b with
  | real a => exact invGammaReal.translate a
  | complex a => exact invGammaComplex.translate a

theorem gammaBlocks (l : List GammaBlock) : EntireOfFiniteOrder (gammaProduct l).denominator := by
  induction l with
  | nil => exact const 1
  | cons b l ih => exact (gammaBlock b).mul ih

theorem realCharacter (d : RealCharacterData) : EntireOfFiniteOrder d.lFactor.denominator :=
  invGammaReal.translate (d.exponent + (d.parity.val : ℂ))

theorem complexCharacter (d : ComplexCharacterData) : EntireOfFiniteOrder d.lFactor.denominator :=
  invGammaComplex.translate (d.exponent + (d.weight.natAbs : ℂ) / 2)

end Langlands.TraceFormula.Ordinary.OutsideRatios.EntireOfFiniteOrder
