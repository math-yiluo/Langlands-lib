import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Global weighted characters on a family of imaginary quotients

The scalar pairing of Mœglin–Waldspurger X.4.9 (1), with the quotient measures,
normalizing factors and evaluated local invariant characters supplied separately.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped SchwartzMap

namespace Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter

section Formula

variable {Λ : Type*} [Fintype Λ] {Q : Λ → Type*} [∀ l, MeasurableSpace (Q l)]
    (μ : ∀ l, Measure (Q l)) (r I : ∀ l, Q l → ℂ)

/-- X.4.9 (1) with `l` ranging over Levis above the fixed Levi, `Q l` the imaginary
quotient for `l`, and `I l` evaluated at zero residual parameter and height. -/
def value : ℂ := ∑ l, ∫ x, r l x * I l x ∂μ l

/-- Absolute convergence before summing the Levi terms. -/
def Converges : Prop := ∀ l, Integrable (fun x => r l x * I l x) (μ l)

theorem value_congr {r' I' : ∀ l, Q l → ℂ}
    (hr : ∀ l, r l =ᵐ[μ l] r' l) (hI : ∀ l, I l =ᵐ[μ l] I' l) :
    value μ r I = value μ r' I' := by
  exact Finset.sum_congr rfl fun l _ => integral_congr_ae ((hr l).mul (hI l))

theorem value_add (J : ∀ l, Q l → ℂ) (hI : Converges μ r I) (hJ : Converges μ r J) :
    value μ r (I + J) = value μ r I + value μ r J := by
  unfold value
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [Pi.add_apply, mul_add, integral_add (hI l) (hJ l)]

theorem value_smul (a : ℂ) : value μ r (a • I) = a • value μ r I := by
  simp only [value, Pi.smul_apply, mul_smul_comm, integral_smul, Finset.smul_sum]

theorem value_sum {ι : Type*} (s : Finset ι) (J : ι → ∀ l, Q l → ℂ)
    (hJ : ∀ i ∈ s, Converges μ r (J i)) :
    value μ r (∑ i ∈ s, J i) = ∑ i ∈ s, value μ r (J i) := by
  unfold value
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum s fun i hi => hJ i hi l

end Formula

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (r : E → ℂ)

/-- An order of integrability as in the growth lemma in X.4.1. -/
def WeightedL1 (N : ℕ) : Prop :=
  Integrable (fun x => r x / ((↑((1 + ‖x‖) ^ N : ℝ)) : ℂ)) μ

/-- Only decay of the values is needed, with no derivative estimates. -/
def RapidDecay (I : E → ℂ) : Prop :=
  AEStronglyMeasurable I μ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ᵐ x ∂μ, (1 + ‖x‖) ^ N * ‖I x‖ ≤ C

variable {μ r} {N : ℕ} {I : E → ℂ} {C : ℝ}

omit [MeasurableSpace E] in
private theorem split_weight (x : E) :
    r x * I x = (r x / ((↑((1 + ‖x‖) ^ N : ℝ)) : ℂ)) *
      (↑((1 + ‖x‖) ^ N : ℝ) * I x) := by
  rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast (show (1 + ‖x‖) ^ N ≠ 0 by positivity))]

/-- The weighted mass controls the scalar pairing at the matching decay order. -/
theorem WeightedL1.norm_integral_le (hr : WeightedL1 μ r N)
    (h : ∀ᵐ x ∂μ, (1 + ‖x‖) ^ N * ‖I x‖ ≤ C) :
    ‖∫ x, r x * I x ∂μ‖ ≤ (∫ x, ‖r x / ((↑((1 + ‖x‖) ^ N : ℝ)) : ℂ)‖ ∂μ) * C := by
  unfold WeightedL1 at hr
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hr.norm.mul_const C)
  filter_upwards [h] with x hx
  rw [split_weight (N := N), norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

variable [BorelSpace E]

theorem WeightedL1.integrable_mul (hr : WeightedL1 μ r N) (hI : AEStronglyMeasurable I μ)
    (h : ∀ᵐ x ∂μ, (1 + ‖x‖) ^ N * ‖I x‖ ≤ C) : Integrable (fun x => r x * I x) μ := by
  unfold WeightedL1 at hr
  simp_rw [split_weight (r := r) (I := I) (N := N)]
  have hmeas : Measurable (fun x : E => (↑((1 + ‖x‖) ^ N : ℝ) : ℂ)) := by fun_prop
  apply hr.mul_bdd (c := C) (hmeas.aestronglyMeasurable.mul hI)
  filter_upwards [h] with x hx
  rwa [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Termwise absolute convergence in X.4.9 from the growth and local decay estimates. -/
theorem converges_of_rapidDecay {Λ : Type*} [Fintype Λ] {Q : Λ → Type*}
    [∀ l, NormedAddCommGroup (Q l)] [∀ l, MeasurableSpace (Q l)] [∀ l, BorelSpace (Q l)]
    {ν : ∀ l, Measure (Q l)} {s J : ∀ l, Q l → ℂ}
    (hs : ∀ l, ∃ n, WeightedL1 (ν l) (s l) n) (hJ : ∀ l, RapidDecay (ν l) (J l)) :
    Converges ν s J := by
  intro l
  obtain ⟨n, hn⟩ := hs l
  obtain ⟨_, h⟩ := (hJ l).2 n
  exact hn.integrable_mul (hJ l).1 h

end Pairing

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {r : E → ℂ} {N : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem schwartz_bound (I : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    (1 + ‖x‖) ^ n * ‖I x‖ ≤
      2 ^ n * (Finset.Iic (n, 0)).sup (schwartzSeminormFamily ℂ E ℂ) I := by
  simpa using! SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℂ) (m := (n, 0)) (k := n) (n := 0) le_rfl le_rfl I x

theorem rapidDecay_schwartz (μ : Measure E) (I : 𝓢(E, ℂ)) : RapidDecay μ I :=
  ⟨I.continuous.aestronglyMeasurable, fun n => ⟨_, Filter.Eventually.of_forall (schwartz_bound I n)⟩⟩

theorem WeightedL1.integrable_schwartz (hr : WeightedL1 μ r N) (I : 𝓢(E, ℂ)) :
    Integrable (fun x => r x * I x) μ :=
  hr.integrable_mul I.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (schwartz_bound I N))

/-- The tempered distribution given by the scalar factor on a single quotient. -/
def WeightedL1.pairing (hr : WeightedL1 μ r N) : 𝓢(E, ℂ) →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ x, r x * f x ∂μ) ?_ ?_ ?_
  · intro f g
    simp only [add_apply, mul_add]
    exact integral_add (hr.integrable_schwartz f) (hr.integrable_schwartz g)
  · intro a f
    simp only [smul_apply, mul_smul_comm, integral_smul, RingHom.id_apply]
  · refine ⟨Finset.Iic (N, 0),
      (∫ x, ‖r x / ((↑((1 + ‖x‖) ^ N : ℝ)) : ℂ)‖ ∂μ) * 2 ^ N, by positivity, fun f => ?_⟩
    rw [mul_assoc]
    exact hr.norm_integral_le (Filter.Eventually.of_forall (schwartz_bound f N))

@[simp] theorem WeightedL1.pairing_apply (hr : WeightedL1 μ r N) (f : 𝓢(E, ℂ)) :
    hr.pairing f = ∫ x, r x * f x ∂μ := rfl

variable {Λ : Type*} [Fintype Λ] {Q : Λ → Type*} [∀ l, NormedAddCommGroup (Q l)]
    [∀ l, NormedSpace ℝ (Q l)] [∀ l, MeasurableSpace (Q l)] [∀ l, BorelSpace (Q l)]
    {ν : ∀ l, Measure (Q l)} {s : ∀ l, Q l → ℂ} {n : Λ → ℕ}
    {D : Type*} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]

/-- A continuous global weighted character on tests whose local transforms
are given as continuous linear maps into the quotient Schwartz spaces. -/
def distribution (hs : ∀ l, WeightedL1 (ν l) (s l) (n l))
    (J : ∀ l, D →L[ℂ] 𝓢(Q l, ℂ)) : D →L[ℂ] ℂ :=
  ∑ l, (hs l).pairing.comp (J l)

@[simp] theorem distribution_apply (hs : ∀ l, WeightedL1 (ν l) (s l) (n l))
    (J : ∀ l, D →L[ℂ] 𝓢(Q l, ℂ)) (f : D) :
    distribution hs J f = value ν s (fun l => J l f) := by
  simp only [distribution, sum_apply, ContinuousLinearMap.comp_apply,
    WeightedL1.pairing_apply, value]

end Distribution

end Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
