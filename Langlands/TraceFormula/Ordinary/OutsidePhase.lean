import Langlands.TraceFormula.Ordinary.OutsideVariation
import Langlands.TraceFormula.Ordinary.OutsideZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Weighted variation for unitary quotients of finite order -/

noncomputable section
set_option autoImplicit false
open Filter Classical Set
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- Representation on the given part of the real axis by a quotient of entire
functions of finite order, with possible common zeros. -/
def FiniteOrderOn (D : Set ℝ) (g : ℝ → ℂ) : Prop :=
  ∃ P Q : ℂ → ℂ, EntireOfFiniteOrder P ∧ EntireOfFiniteOrder Q ∧
    (∃ c, Q c ≠ 0) ∧ ∀ x ∈ D, P x = g x * Q x

variable {g : ℝ → ℂ} {P Q : ℂ → ℂ} {x : ℝ}

/-- A nonstationary tangent to the unit circle with a vanishing coordinate
is based at a fourth root of unity. -/
theorem critical_fourth (hd : DifferentiableAt ℝ g x) (hu : ∀ y, ‖g y‖ = 1)
    (hx : (deriv g x).re = 0 ∨ (deriv g x).im = 0) :
    deriv g x * (g x ^ 4 - 1) = 0 := by
  have he (y : ℝ) : g y * conj (g y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have hc : HasDerivAt (fun y => conj (g y)) (conj (deriv g x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
  have ht := hd.hasDerivAt.mul hc
  change HasDerivAt (fun y => g y * conj (g y)) _ x at ht
  rw [show (fun y => g y * conj (g y)) = fun _ => (1 : ℂ) from funext he] at ht
  have h := ht.unique (hasDerivAt_const x (1 : ℂ))
  have hn := he x
  rcases hx with hr | hi
  · have h' : conj (deriv g x) = -deriv g x := by apply Complex.ext <;> simp [hr]
    rw [h', mul_neg, ← sub_eq_add_neg, mul_comm (g x), ← mul_sub] at h
    rcases mul_eq_zero.mp h with hz | hz
    · rw [hz, zero_mul]
    rw [sub_eq_zero.mp hz] at hn
    rw [show g x ^ 4 = g x * g x * (g x * g x) by ring, hn]
    ring
  · have h' : conj (deriv g x) = deriv g x := by apply Complex.ext <;> simp [hi]
    rw [h', mul_comm (g x), ← mul_add] at h
    rcases mul_eq_zero.mp h with hz | hz
    · rw [hz, zero_mul]
    rw [eq_neg_of_add_eq_zero_left hz, mul_neg, neg_eq_iff_eq_neg] at hn
    rw [show g x ^ 4 = g x * g x * (g x * g x) by ring, hn]
    ring

private def criticalFunction (P Q : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv P z * Q z - P z * deriv Q z) * (P z ^ 4 - Q z ^ 4)

private theorem criticalFunction_eq (ha : AnalyticOnNhd ℝ g univ) (hp : EntireOfFiniteOrder P)
    (hq : EntireOfFiniteOrder Q) (he : ∀ x : ℝ, P x = g x * Q x) (t : ℝ) :
    criticalFunction P Q t = deriv g t * (g t ^ 4 - 1) * Q t ^ 6 := by
  have hd := (hp.1 t trivial).differentiableAt.hasDerivAt.comp_ofReal (z := t)
  rw [show (fun x : ℝ => P x) = fun x => g x * Q x from funext he] at hd
  have hd' := (ha t trivial).differentiableAt.hasDerivAt.mul
    ((hq.1 t trivial).differentiableAt.hasDerivAt.comp_ofReal (z := t))
  unfold criticalFunction
  rw [hd.unique hd', he]
  ring

private theorem eventually_ne_fourth (hd : DifferentiableAt ℝ g x) (hn : deriv g x ≠ 0)
    (hu : ‖g x‖ = 1) : ∀ᶠ y in 𝓝[≠] x, g y ^ 4 ≠ 1 := by
  by_cases h : g x ^ 4 = 1
  · have hne := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero : ‖g x‖ ≠ 0)
    have ht := (hd.hasDerivAt.pow 4).tendsto_nhdsNE
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hne)) hn)
    rw [← h]
    exact ht.eventually self_mem_nhdsWithin
  · exact eventually_nhdsWithin_of_eventually_nhds ((hd.continuousAt.pow 4).eventually_ne h)

theorem EntireOfFiniteOrder.eventually_real_ne (hq : EntireOfFiniteOrder Q)
    (hn : ∃ c, Q c ≠ 0) (t : ℝ) : ∀ᶠ y : ℝ in 𝓝[≠] t, Q y ≠ 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (t : ℂ), Q z ≠ 0 := by
    by_contra! he
    obtain ⟨c, hc⟩ := hn
    exact hc (hq.1.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ _) he (mem_univ c))
  exact ((hasDerivAt_id t).ofReal_comp.tendsto_nhdsNE (by simp)).eventually h

/-- The critical point bound for a nonconstant phase follows by counting the
zeros of one entire function, including any common zeros of the quotient. -/
theorem FiniteOrderOn.critical (hg : FiniteOrderOn univ g)
    (ha : AnalyticOnNhd ℝ g univ) (hu : ∀ y, ‖g y‖ = 1)
    (hn : ¬ ∃ c, ∀ x, g x = c) : CriticalBound g := by
  obtain ⟨P, Q, hp, hq, hnq, he⟩ := hg
  have hid := criticalFunction_eq ha hp hq (fun t => he t trivial)
  have hd : Differentiable ℝ g := fun x => (ha x trivial).differentiableAt
  obtain ⟨x, hx⟩ : ∃ x, deriv g x ≠ 0 := by
    by_contra! h
    exact hn ⟨g 0, fun x => is_const_of_deriv_eq_zero hd h x 0⟩
  have h₁ : ∀ᶠ y in 𝓝[≠] x, deriv g y ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds ((ha x trivial).deriv.continuousAt.eventually_ne hx)
  obtain ⟨t, ⟨h₁t, h₂t⟩, h₃t⟩ := ((h₁.and (eventually_ne_fourth (hd x) hx (hu x))).and
    (hq.eventually_real_ne hnq x)).exists
  have hf : EntireOfFiniteOrder (criticalFunction P Q) :=
    ((hp.derivative.mul hq).sub (hp.mul hq.derivative)).mul (hp.pow_four.sub hq.pow_four)
  have ht : criticalFunction P Q t ≠ 0 := by
    rw [hid]
    exact mul_ne_zero (mul_ne_zero h₁t (sub_ne_zero.mpr h₂t)) (pow_ne_zero _ h₃t)
  obtain ⟨K, d, hK, hs⟩ := hf.count_real ht
  refine ⟨K, d, hK, fun n => ?_⟩
  obtain ⟨s, hc, hs⟩ := hs n
  refine ⟨s, hc, fun y hy he => hs y hy ?_⟩
  rw [hid, critical_fourth (hd y) hu he, zero_mul]

/-- Growth on a dense regular set suffices for the analytic representative. -/
theorem weightedVariation_of_finiteOrder {D : Set ℝ} (hg : FiniteOrderOn D g)
    (hm : MeromorphicOn g univ) (hd : Dense D) (hc : ∀ x ∈ D, ContinuousAt g x)
    (hu : ∀ x ∈ D, ‖g x‖ = 1) : WeightedVariation g := by
  obtain ⟨ha, hn⟩ := analytic_phase hm hd hu
  apply weightedVariation_of_critical ha hn
  by_cases h : ∃ c, ∀ x, phase g x = c
  · exact Or.inl h
  refine Or.inr (FiniteOrderOn.critical ?_ ha hn h)
  obtain ⟨P, Q, hp, hq, hnq, he⟩ := hg
  refine ⟨P, Q, hp, hq, hnq, ?_⟩
  have hP : Continuous (fun x : ℝ => P x) := hp.1.continuous.comp Complex.continuous_ofReal
  have hQ : Continuous (fun x : ℝ => Q x) := hq.1.continuous.comp Complex.continuous_ofReal
  have heq : (fun x : ℝ => P x) = (fun x => phase g x * Q x) := by
    apply Continuous.ext_on hd hP (ha.continuous.mul hQ)
    intro x hx
    change P x = phase g x * Q x
    rw [phase_eq hm ha (hc x hx), he x hx]
  exact fun x _ => congrFun heq x

open OutsideEstimate Langlands.GMFamily

theorem estimate_phaseSlope {D : Set ℝ} (hg : FiniteOrderOn D g)
    (hm : MeromorphicOn g univ) (hd : Dense D) (hc : ∀ x ∈ D, ContinuousAt g x)
    (hu : ∀ x ∈ D, ‖g x‖ = 1) (c : ℂ) : AnalyticEstimate (phaseSlope c g) := by
  obtain ⟨ha, hn⟩ := analytic_phase hm hd hu
  obtain ⟨N, hN⟩ := weightedVariation_of_finiteOrder hg hm hd hc hu
  refine ⟨analytic_phaseSlope ha hn c, N, ?_⟩
  simpa only [phaseSlope, norm_mul, norm_div, hn, div_one, mul_div_assoc] using
    hN.const_mul ‖c‖

variable {E : Type*} {P₀ : Finset E} {D : E → Set ℝ} {s : Factors E}

theorem localSlope_finiteOrder (hs : Regular P₀ D s)
    (hD : ∀ β ∈ P₀, IsOpen (D β) ∧ Dense (D β))
    (hm : ∀ β ∈ P₀, MeromorphicOn (oppositeRatio s β) univ)
    (hu : ∀ β ∈ P₀, ∀ t ∈ D β, ‖s.neg β t‖ = ‖s.pos β t‖)
    (hf : ∀ β ∈ P₀, FiniteOrderOn (D β) (oppositeRatio s β)) :
    SlopeEstimate P₀ D (localSlope s) (fun β => phaseSlope (1 / 2) (oppositeRatio s β)) := by
  intro β hβ
  obtain ⟨ho, hd⟩ := hD β hβ
  have hn : ∀ t ∈ D β, ‖oppositeRatio s β t‖ = 1 := by
    intro t ht
    rw [oppositeRatio, Pi.div_apply, norm_div, hu β hβ t ht,
      div_self (norm_ne_zero_iff.mpr (hs β hβ t ht).2.1)]
  have hc : ∀ t ∈ D β, ContinuousAt (oppositeRatio s β) t := by
    intro t ht
    obtain ⟨h₁, h₂, h₃, -⟩ := hs β hβ t ht
    exact (h₃.div h₁ h₂).continuousAt
  refine ⟨estimate_phaseSlope (hf β hβ) (hm β hβ) hd hc hn _, fun t ht => ?_⟩
  exact (localSlope_eq hs hβ ht).trans
    (phaseSlope_eq (hm β hβ) (analytic_phase (hm β hβ) hd hn).1 ho hc ht _).symm

/-- The outside estimate for equal-modulus pairs whose quotient has finite order. -/
theorem extends_finiteOrder [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P₀ ∈ parabolics R a) (hs : Regular P₀ D s)
    (hD : ∀ β ∈ P₀, IsOpen (D β) ∧ Dense (D β))
    (hm : ∀ β ∈ P₀, MeromorphicOn (oppositeRatio s β) univ)
    (hu : ∀ β ∈ P₀, ∀ t ∈ D β, ‖s.neg β t‖ = ‖s.pos β t‖)
    (hf : ∀ β ∈ P₀, FiniteOrderOn (D β) (oppositeRatio s β)) :
    Extends R a D (raw R a P₀ s)
      (polynomial R a P₀ (fun β => phaseSlope (1 / 2) (oppositeRatio s β))) :=
  extends_raw hR ha hP (localSlope_finiteOrder hs hD hm hu hf)

end Langlands.TraceFormula.Ordinary.OutsideRatios
