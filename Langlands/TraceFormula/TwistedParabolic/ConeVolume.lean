import Langlands.Analysis.ConeIntegralPolynomialExponential
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Homogeneous polynomiality of the signed cone volume -/

noncomputable section

open MeasureTheory Module Polynomial

namespace Langlands.Analysis

open Global PolyExpLimit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A polynomial scaling with a single degree for positive real scalars belongs
to the span of monomials of exactly that degree. -/
theorem mem_homPol_of_pos_smul {n d : ℕ} {P : V → ℂ} (hp : P ∈ polynomialFunctions V n)
    (hs : ∀ (t : ℝ), 0 < t → ∀ v, P (t • v) = (t : ℂ) ^ d * P v) : P ∈ homPol V d := by
  classical
  obtain ⟨H,hH,h⟩ := exists_homogeneous hp
  have he (v : V) : C (P v) * X ^ d =
      ∑ j ∈ Finset.range (n + 1), C (H j v) * X ^ j := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨t,ht,rfl⟩
    change Polynomial.eval (t : ℂ) _ = Polynomial.eval (t : ℂ) _
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, homPol_smul (hH _),
      mul_comm (P v), mul_comm (H _ v)] using (hs t ht v).symm.trans (h (t • v))
  by_cases hd : d ∈ Finset.range (n + 1)
  · have hP : P = H d := by
      funext v
      have e := congrArg (fun q : ℂ[X] => q.coeff d) (he v)
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, hd] using e
    exact hP.symm ▸ hH d
  · have hP : P = 0 := by
      funext v
      have e := congrArg (fun q : ℂ[X] => q.coeff d) (he v)
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, hd] using e
    exact hP.symm ▸ (homPol V d).zero_mem

namespace ConeIntegral

variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) (a w : ι → E →ₗ[ℝ] ℝ)

/-- Haar integral of the signed product of differences of strict half-space tests. -/
def signedVolume (x : ι → ℝ) : ℂ := ∫ h, gammaProd a w h x ∂m

omit [MeasurableSpace E] [BorelSpace E] in
theorem gammaProd_pos_smul (x : ι → ℝ) (h : E) {t : ℝ} (ht : 0 < t) :
    gammaProd a w (t • h) (t • x) = gammaProd a w h x := by
  simp only [gammaProd, map_smul, Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ ht,
    mul_pos_iff_of_pos_left ht]

variable [m.IsAddHaarMeasure] [FiniteDimensional ℝ E]

theorem signedVolume_pos_smul (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    signedVolume m a w (t • x) = (t : ℂ) ^ finrank ℝ E * signedVolume m a w x := by
  have he (h : E) : gammaProd a w h (t • x) = gammaProd a w (t⁻¹ • h) x := by
    simpa only [smul_inv_smul₀ ht.ne'] using gammaProd_pos_smul a w x (t⁻¹ • h) ht
  unfold signedVolume
  simp_rw [he]
  rw [Measure.integral_comp_inv_smul_of_nonneg m (fun h => gammaProd a w h x) ht.le,
    Complex.real_smul, Complex.ofReal_pow]

variable [DecidableEq ι] {a w}

/-- The degree bound from polynomial exponentials sharpens to the dimension
by the dilation identity for the Haar integral. -/
theorem signedVolume_mem_homPol (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    (ν : E →ₗ[ℝ] ℝ) (hν : ∀ S i h, mixed a w S h = bvec i → ν h < 0) :
    signedVolume m a w ∈ homPol (ι → ℝ) (finrank ℝ E) := by
  obtain ⟨k,lam,d,P,hlam,hP,_,he⟩ := coneIntegral_isPolyExpWithin hb m hbdd ν hν
    (const_mem_pol (V := E) 0 1) 0
  have hz (i : Fin k) : lam i = 0 := by
    obtain ⟨S,hs⟩ := hlam i
    exact hs.symm.trans rfl
  have heq : signedVolume m a w = ∑ i, P i := by
    funext x
    simpa only [signedVolume, coneIntegral, hz, LinearMap.zero_apply, Complex.exp_zero,
      one_mul, mul_one, Finset.sum_apply] using he x
  refine mem_homPol_of_pos_smul (n := ∑ i, d i) ?_ (fun t ht x => signedVolume_pos_smul m a w x ht)
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => pol_mono ?_ (hP i)
  exact Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

end ConeIntegral
end Langlands.Analysis
