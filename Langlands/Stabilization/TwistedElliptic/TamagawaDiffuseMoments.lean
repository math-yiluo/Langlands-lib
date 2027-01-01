import Langlands.Stabilization.TwistedElliptic.TamagawaHeckePowers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Monic

/-! # Lifting a diffuse moment law to a circle -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

private def halfRe (z : Circle) : unitInterval :=
  ⟨(1 + (z : ℂ).re) / 2, by
    have hz := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe, abs_le] at hz
    constructor <;> linarith⟩

private theorem halfRe_continuous : Continuous halfRe :=
  Continuous.subtype_mk (by fun_prop) _

private def liftArc (x : unitInterval) : Circle :=
  Circle.exp (Real.arccos (2 * (x : ℝ) - 1))

private theorem liftArc_inverse : Function.LeftInverse halfRe liftArc := by
  intro x
  apply Subtype.ext
  change (1 + (liftArc x : ℂ).re) / 2 = (x : ℝ)
  rw [liftArc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.cos_arccos (by linarith [x.2.1]) (by linarith [x.2.2])]
  ring

open _root_.Polynomial in
private theorem halfRe_laurent :
    ∃ (p : Polynomial ℂ) (d : ℕ), d < p.natDegree ∧
      ∀ z : Circle, p.eval (z : ℂ) = ((halfRe z : ℝ) : ℂ) * (z : ℂ) ^ d := by
  refine ⟨C (1 / 4) * (X + C 1) ^ 2, 1, ?_, fun z => ?_⟩
  · rw [natDegree_C_mul (by norm_num), natDegree_pow_X_add_C]
    decide
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, pow_one, halfRe]
  push_cast
  have h : (z : ℂ) * conj (z : ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have h2 := Complex.add_conj (z : ℂ)
  push_cast at h2
  linear_combination -h / 4 + (z : ℂ) / 4 * h2

/-- A measurable observable in the unit interval with null level sets has Laurent moments. -/
theorem hasLaurentMoments_of_null_fibers {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (q : X → unitInterval) (hq : Measurable q)
    (hnull : ∀ t, μ (q ⁻¹' {t}) = 0) {m : ℕ → ℝ}
    (hm : ∀ k, m k = ∫ x, (q x : ℝ) ^ k ∂μ) : HasLaurentMoments m := by
  let σ := μ.map (liftArc ∘ q)
  have ha : Measurable (liftArc ∘ q) :=
    (Circle.exp.continuous.comp (Real.continuous_arccos.comp
      (show Continuous (fun x : unitInterval => 2 * (x : ℝ) - 1) by fun_prop))).measurable.comp hq
  have : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr ‹_›
  have : NullSingletonClass σ := by
    refine ⟨fun z => ?_⟩
    rw [show σ = μ.map (liftArc ∘ q) from rfl, Measure.map_apply ha (measurableSet_singleton z)]
    apply measure_mono_null _ (hnull (halfRe z))
    intro x hx
    change liftArc (q x) = z at hx
    exact (liftArc_inverse (q x)).symm.trans (congrArg halfRe hx)
  let N : Measure Unit := Measure.dirac ()
  refine ⟨Unit, inferInstance, N, inferInstance, σ, inferInstance, inferInstance, N.prod σ,
    inferInstance, halfRe ∘ Prod.snd, Measure.AbsolutelyContinuous.rfl,
    halfRe_continuous.measurable.comp measurable_snd, fun _ => halfRe_laurent, fun k => ?_⟩
  rw [hm, show N = Measure.dirac () from rfl, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable
      (show Continuous (fun t : Unit × Circle => ((halfRe ∘ Prod.snd) t : ℝ) ^ k) from
        (halfRe_continuous.comp continuous_snd).subtype_val.pow k).aestronglyMeasurable]
  change _ = ∫ z, (halfRe z : ℝ) ^ k ∂(μ.map (liftArc ∘ q))
  rw [integral_map ha.aemeasurable (show Continuous (fun z => (halfRe z : ℝ) ^ k) from
    halfRe_continuous.subtype_val.pow k).aestronglyMeasurable]
  simp only [Function.comp_apply, liftArc_inverse _]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
