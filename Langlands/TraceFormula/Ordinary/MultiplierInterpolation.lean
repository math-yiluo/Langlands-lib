import Langlands.TraceFormula.Ordinary.MultiplierProjection
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # Recovering multiplier bounds from deep truncation parameters -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

open Filter Langlands.Global Langlands.GroupScheme.RealTorusSpace
open Langlands.Stabilization.Ordinary.Spectral.Multiplier
open scoped Classical

namespace Langlands.TraceFormula.Truncation

variable {E ι I : Type*} [AddCommGroup E] [Module ℝ E]

/-- The same step works for all the labels. The loss from extrapolating a
finite absolute sum depends only on the polynomial degree. -/
theorem sum_norm_extrapolate_le (s : Finset I) (a : I → ℕ → ℂ) (d : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ n ≤ d, ∑ i ∈ s, ‖a i n‖ ≤ b) :
    ∑ i ∈ s, ‖extrapolate d (a i)‖ ≤ 3 ^ d * b := by
  induction d generalizing a b with
  | zero => simpa only [extrapolate, pow_zero, one_mul] using ha 0 le_rfl
  | succ d ih =>
    let e (i : I) (n : ℕ) := a i (n+1) - a i n
    have he : ∀ n ≤ d, ∑ i ∈ s, ‖e i n‖ ≤ b + b := by
      intro n hn
      refine (Finset.sum_le_sum fun i _ => norm_sub_le (a i (n+1)) (a i n)).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add (ha _ (Nat.succ_le_succ hn)) (ha _ (hn.trans (Nat.le_succ _)))
    simp only [extrapolate]
    refine (Finset.sum_le_sum fun i _ => norm_sub_le (a i 0) (extrapolate d (e i))).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add (ha _ (Nat.zero_le _)) (ih e (add_nonneg hb hb) he)).trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num)
      (n := d)) hb]

/-- Sample ordinary polynomial values along a ray with depth proportional
to the support radius. The given seminorm grows at most linearly. -/
theorem Chamber.linear_samples (D : Chamber E ι) (x : E) (p : Seminorm ℝ E) (d : ℕ)
    {c : ℝ} (hc : 0 ≤ c) : ∃ b : ℝ, 0 ≤ b ∧ ∀ N : ℝ, 0 < N → ∃ h : E, ∀ n ≤ d,
    D.Deep (c * (1 + N)) (x + (n + 1) • h) ∧ p (x + (n + 1) • h) ≤ b * (1 + N) := by
  let := D.finite
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i, (c + |D.root i x|) / D.root i D.direction ≤ t :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨t, ht⟩ := hev.exists
  let z := t • D.direction
  have hz (i : ι) : c + |D.root i x| ≤ D.root i z := by
    rw [show z = _ from rfl, map_smul, smul_eq_mul]
    exact (div_le_iff₀ (D.positive i)).mp (ht i)
  refine ⟨p x + (d + 1 : ℝ) * p z, by positivity, ?_⟩
  intro N hN
  refine ⟨(1 + N) • z, ?_⟩
  intro n hn
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  constructor
  · intro i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hp : 0 ≤ D.root i z := (add_nonneg hc (abs_nonneg _)).trans (hz i)
    have hnz : 0 ≤ (n : ℝ) * ((1 + N) * D.root i z) := by positivity
    nlinarith [hz i, neg_le_abs (D.root i x),
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans (hz i)) hN.le]
  · refine (map_add_le_add p _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hn' : (n : ℝ) ≤ d := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_right (add_le_add_left hn' 1) (show 0 ≤ (1 + N) * p z by positivity)
    nlinarith [mul_nonneg (show 0 ≤ p x by positivity) hN.le]

end Langlands.TraceFormula.Truncation

namespace Langlands.TraceFormula.Ordinary.GlobalInput.Spectrum

open Langlands.TraceFormula.Truncation
attribute [local instance] affineHom affine finiteType

variable {F : Type} [Field F] [NumberField F] {B : GlobalInput F} (P : B.Spectrum)

/-- The polynomial for each cuspidal label evaluated at the common
truncation origin. The variable is in the real torus space of the minimal pair. -/
structure LabelPolynomials where
  value : P.X → B.A.D.normOne → V B.T.torus → ℂ
  polynomial : ∀ i f, value i f ∈ polynomialFunctions (V B.T.torus) B.T.degree
  origin : ∀ i f, value i f B.T.origin = P.terms.J i f

namespace LabelPolynomials

variable {P} (J : P.LabelPolynomials) {E W : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Group W] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ : W →* E ≃ₗᵢ[ℝ] E} {u : (E → ℂ) → B.A.D.normOne}
  (p : Seminorm ℝ (V B.T.torus)) (m : ℕ) {c C k r : ℝ}

private theorem power_bound {N b : ℝ} (hb : 0 ≤ b) (hN : 0 < N) (m : ℕ) :
    (1 + b * (1 + N)) ^ m ≤ (1 + b) ^ m * Real.exp (m * N) := by
  rw [Real.exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (show 1 + b * (1 + N) ≤ (1 + b) * (N + 1) by linarith).trans
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp N) (by positivity))

/-- A polynomial loss in the depth of truncation is absorbed by the
exponential in the multiplier support bound. -/
theorem envelope (hc : 0 ≤ c) (hC : 0 ≤ C) (hk : 0 < k) (hr : 0 ≤ r)
    (hfin : ∀ R : ℝ, ∃ s : Finset ℝ, ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      ∀ i, P.selectedLabel i → P.radius i ≤ R → P.terms.J i (u g) ≠ 0 → P.radius i ∈ s)
    (hdeep : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      ∀ T, B.T.chamber.Deep (c * (1 + N)) T → ∀ R : ℝ, 0 < R →
      ∀ U : ℝ, 0 < U → TailBound ρ r R g U → ∀ s : Finset P.X,
      (∀ i ∈ s, P.selectedLabel i ∧ R < P.radius i) →
      ∑ i ∈ s, ‖J.value i (u g) T‖ ≤ (1 + p T) ^ m * C * Real.exp (k * N) * U) :
    ∃ C', P.LabelEnvelope ρ u C' (k + m) r := by
  obtain ⟨b, hb, hs⟩ := B.T.chamber.linear_samples B.T.origin p B.T.degree hc
  refine ⟨3 ^ B.T.degree * (1 + b) ^ m * C, by positivity, by positivity, hr, hfin, ?_⟩
  intro R hR N hN g hg U hU hu s hsub
  obtain ⟨h, hh⟩ := hs N hN
  let a (i : P.X) (n : ℕ) := J.value i (u g) (B.T.origin + (n + 1) • h)
  have he (i : P.X) : P.terms.J i (u g) = extrapolate B.T.degree (a i) := by
    rw [extrapolate_eq (J.polynomial i (u g)) B.T.origin h (a i) (fun _ _ => rfl), J.origin]
  simp only [he]
  have hu' : 0 ≤ ((1 + b) ^ m * Real.exp (m * N) * C * Real.exp (k * N) * U) := by positivity
  refine le_trans (sum_norm_extrapolate_le s a B.T.degree hu' ?_) (le_of_eq ?_)
  · intro n hn
    obtain ⟨hd, hp⟩ := hh n hn
    refine (hdeep N hN g hg _ hd R hR U hU hu s hsub).trans ?_
    have hl := (pow_le_pow_left₀ (show 0 ≤ 1 + p (B.T.origin + (n+1) • h) by positivity)
      (add_le_add_right hp 1) m).trans (power_bound hb hN m)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl hC) (Real.exp_pos _).le) hU.le
  · rw [add_mul, Real.exp_add]
    ring

end LabelPolynomials
end Langlands.TraceFormula.Ordinary.GlobalInput.Spectrum
