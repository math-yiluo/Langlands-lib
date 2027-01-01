import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.Basic

/-! # Real projections of finitely generated algebras of observables -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem exists_separating_parameter (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
    ∃ t : ℝ, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f x + t * g x = f y + t * g y → f x = f y ∧ g x = g y := by
  let p := fun (z : X × X) (t : ℝ) => f z.1 + t * g z.1 = f z.2 + t * g z.2 →
    f z.1 = f z.2 ∧ g z.1 = g z.2
  have hp : MeasurableSet {z : (X × X) × ℝ | p z.1 z.2} := by
    simp only [p, imp_iff_not_or, Set.ofPred_or, Set.ofPred_and]
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl.union
      ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
        (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
  have ha : ∀ᵐ z ∂μ.prod μ, ∀ᵐ t ∂(volume : Measure ℝ), p z t := by
    filter_upwards with z
    filter_upwards [Measure.ae_ne volume ((f z.2 - f z.1) / (g z.1 - g z.2))] with t ht
    intro heq
    by_cases h : g z.1 = g z.2
    · exact ⟨by rw [h] at heq; exact add_right_cancel heq, h⟩
    exact (ht ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith))).elim
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := p) hp).mp ha).exists
  exact ⟨t, Measure.ae_ae_of_ae_prod ht⟩

variable {A : Type*} [Ring A] [Algebra ℂ A] (χ : X → A →ₐ[ℂ] ℂ)
  (hc : ∀ a, Measurable fun x => χ x a)

include hc in
private theorem exists_project_finset (s : Finset A) :
    ∃ a : A, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (χ x a).re = (χ y a).re →
      ∀ b ∈ s, (χ x b).re = (χ y b).re := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, .of_forall fun x => .of_forall fun y _ b hb => (Finset.notMem_empty b hb).elim⟩
  | @insert b s _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨t, ht⟩ := exists_separating_parameter μ _ _
      (Complex.continuous_re.measurable.comp (hc a)) (Complex.continuous_re.measurable.comp (hc b))
    refine ⟨a + (t : ℂ) • b, ?_⟩
    filter_upwards [ha, ht] with x hx hx'
    filter_upwards [hx, hx'] with y hy hy'
    simp only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    intro he c hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact (hy' he).2
    · exact hy (hy' he).1 c hmem

include hc in
private theorem exists_project_algebra (hA : Algebra.FiniteType ℂ A) :
    ∃ a : A, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (χ x a).re = (χ y a).re → χ x = χ y := by
  classical
  obtain ⟨s, hs⟩ := hA.out
  obtain ⟨a, ha⟩ := exists_project_finset μ χ hc (s ∪ s.image (fun b => Complex.I • b))
  refine ⟨a, ?_⟩
  filter_upwards [ha] with x hx
  filter_upwards [hx] with y hy
  intro he
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro b hb
  apply Complex.ext (hy he b (Finset.mem_union_left _ hb))
  have hh := hy he (Complex.I • b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
  simpa using hh

include hc in
/-- A real part of a single element has null level sets whenever no character is
bounded for the quadratic form obtained by integration. -/
theorem exists_null_projection (hA : Algebra.FiniteType ℂ A)
    (hi : ∀ f, Integrable (fun x => ‖χ x f‖ ^ 2) μ)
    (hu : ∀ (ψ : A →ₐ[ℂ] ℂ) (C : ℝ), ∃ f, C * (∫ x, ‖χ x f‖ ^ 2 ∂μ) < ‖ψ f‖ ^ 2) :
    ∃ a : A, ∀ t : ℝ, μ {x | (χ x a).re = t} = 0 := by
  obtain ⟨a, ha⟩ := exists_project_algebra μ χ hc hA
  refine ⟨a, fun t => ?_⟩
  let S := {x | (χ x a).re = t}
  by_contra h
  obtain ⟨x, hx, hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae ha)
  have hpos : 0 < μ.real S := ENNReal.toReal_pos h (measure_ne_top μ S)
  obtain ⟨f, hf⟩ := hu (χ x) (μ.real S)⁻¹
  have he : (∫ y in S, ‖χ y f‖ ^ 2 ∂μ) = μ.real S * ‖χ x f‖ ^ 2 := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_congr_ae
    have hs : MeasurableSet S :=
      measurableSet_eq_fun (Complex.continuous_re.measurable.comp (hc a)) measurable_const
    filter_upwards [ae_restrict_of_ae hx', ae_restrict_mem hs] with y hy hy'
    change (χ x a).re = t at hx
    change (χ y a).re = t at hy'
    rw [hy (hx.trans hy'.symm)]
  refine (not_lt_of_ge ?_ hf)
  rw [le_inv_mul_iff₀ hpos, ← he]
  exact setIntegral_le_integral (hi f) (.of_forall fun _ => sq_nonneg _)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
