import Langlands.TraceFormula.Ordinary.PhaseFactors
import Langlands.TraceFormula.Ordinary.RegularGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Conjugate pairs of rank-one factors -/

noncomputable section
set_option autoImplicit false

open Filter Complex
open scoped Topology ComplexConjugate
open scoped Real

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {p : X → Y} {u : X → ℝ}

/-- A scalar factor analytic wherever nonzero, with a phase extending
its conjugate divided by itself along all rays through the given centers. -/
def ScalarPhase (p : X → Y) (u : X → ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, (∀ d : ℝ, PhaseRay p (fun x t => g (u x + t * d))) ∧
    ∀ v : ℝ, f v ≠ 0 → AnalyticAt ℝ f v ∧ conj (f v) / f v = g v

namespace ScalarPhase

variable {f h : ℝ → ℂ}

theorem const (p : X → Y) (u : X → ℝ) (z : ℂ) : ScalarPhase p u (fun _ => z) := by
  by_cases hz : z = 0
  · exact ⟨fun _ => 1, fun _ => PhaseRay.const p (by simp), fun _ hn => (hn hz).elim⟩
  refine ⟨fun _ => conj z / z, fun d => PhaseRay.const p ?_, fun _ _ => ⟨analyticAt_const, rfl⟩⟩
  rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

theorem mul (hf : ScalarPhase p u f) (hh : ScalarPhase p u h) :
    ScalarPhase p u (fun v => f v * h v) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨k, hk, he'⟩ := hh
  refine ⟨fun v => g v * k v, fun d => (hg d).mul (hk d), fun v hv => ?_⟩
  obtain ⟨hf, hh⟩ := mul_ne_zero_iff.mp hv
  refine ⟨(he v hf).1.mul (he' v hh).1, ?_⟩
  rw [map_mul, mul_div_mul_comm, (he v hf).2, (he' v hh).2]

theorem inv (hf : ScalarPhase p u f) : ScalarPhase p u (fun v => (f v)⁻¹) := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨fun v => (g v)⁻¹, fun d => (hg d).inv, fun v hv => ?_⟩
  have hn : f v ≠ 0 := by simpa using hv
  exact ⟨(he v hn).1.inv hn, by simp only [map_inv₀, ← inv_div', (he v hn).2]⟩

theorem div (hf : ScalarPhase p u f) (hh : ScalarPhase p u h) :
    ScalarPhase p u (fun v => f v / h v) := by
  simpa only [div_eq_mul_inv] using hf.mul hh.inv

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, ScalarPhase p u (f i)) :
    ScalarPhase p u (fun v => ∏ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const p u 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem affine {b c : ℝ} (hf : ScalarPhase p (fun x => b + u x * c) f) :
    ScalarPhase p u (fun v => f (b + v * c)) := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨fun v => g (b + v * c), fun d => ?_, fun v hv => ?_⟩
  · simpa only [add_mul, mul_assoc, add_assoc] using hg (d * c)
  · have ht : AnalyticAt ℝ (fun v => b + v * c) v :=
      analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    exact ⟨(he _ hv).1.comp_of_eq ht rfl, (he _ hv).2⟩

theorem gamma (hu : Measurable u) (hb : PolynomialBound p u) (a : ℝ) :
    ScalarPhase p u (fun v => Gamma ((a : ℂ) + v * I)) := by
  refine ⟨fun v => (gammaPhase.regular a v)⁻¹,
    fun d => (gammaPhase.control hu hb d a).inv, fun v hv => ⟨?_, ?_⟩⟩
  · have ht : AnalyticAt ℝ (fun x : ℝ => (a : ℂ) + x * I) v :=
      analyticAt_const.add ((ofRealCLM.analyticAt _).mul analyticAt_const)
    have hg := (differentiable_one_div_Gamma.analyticAt ((a : ℂ) + v * I)).restrictScalars
      (𝕜 := ℝ)
    have ha : AnalyticAt ℝ (fun x : ℝ => Gamma ((a : ℂ) + x * I))⁻¹ v :=
      hg.comp_of_eq ht rfl
    simpa only [inv_inv] using ha.inv (inv_ne_zero hv)
  · have he : (a : ℂ) - v * I = conj ((a : ℂ) + v * I) := by simp [sub_eq_add_neg]
    simp only [gammaPhase.regular_eq hv, gammaPhase, inv_div, he, Gamma_conj]

theorem exponential (p : X → Y) (hu : Measurable u) (w : ℂ) :
    ScalarPhase p u (fun v => exp (v * w)) := by
  let g := fun v : ℝ => exp (v * (conj w - w))
  have hn (v : ℝ) : ‖g v‖ = 1 := by simp [g, norm_exp]
  refine ⟨g, fun d => ⟨?_, fun x => hn _⟩, fun v _ => ⟨?_, ?_⟩⟩
  · have hm : Measurable (fun x => g (u x)) := by unfold g; fun_prop
    have hb : PolynomialBound p (fun x => g (u x)) := ⟨0, 1, by simp [hn]⟩
    have he : (fun x t => g (u x + t * d)) =
        fun x (t : ℝ) => g (u x) * exp (t * (d * (conj w - w))) := by
      funext x t
      simp only [g, ofReal_add, ofReal_mul, add_mul, mul_assoc, exp_add]
    rw [he]
    exact ⟨(RayControl.base hm hb).mul (RayControl.exponential p _)⟩
  · exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      ((ofRealCLM.analyticAt v).mul (analyticAt_const (v := w)))
  · simp only [g, mul_sub, exp_sub, ← exp_conj, map_mul, conj_ofReal]

theorem cpow (p : X → Y) (hu : Measurable u) {z : ℂ} (hz : z ≠ 0) (b c : ℂ) :
    ScalarPhase p u (fun v => z ^ (b + v * c)) := by
  have he : (fun v : ℝ => z ^ (b + v * c)) =
      fun v : ℝ => exp (log z * b) * exp (v * (log z * c)) := by
    funext v
    rw [cpow_def_of_ne_zero hz, mul_add, exp_add, mul_left_comm (log z) (v : ℂ)]
  rw [he]
  exact (const p u _).mul (exponential p hu _)

theorem gammaReal (hu : Measurable u) (hb : PolynomialBound p u) (a : ℝ) :
    ScalarPhase p u (fun v => Gammaℝ ((a : ℂ) + v * I)) := by
  have hπ := cpow p hu (z := (π : ℂ)) (by exact_mod_cast Real.pi_ne_zero)
    (-(a : ℂ) / 2) (-I / 2)
  have hg := affine (b := 0) (c := 1 / 2) (u := u)
    (gamma (measurable_const.add (hu.mul measurable_const))
      ((PolynomialBound.const p _).add (hb.mul (PolynomialBound.const p _))) (a / 2))
  have he : (fun v : ℝ => Gammaℝ ((a : ℂ) + v * I)) =
      fun v : ℝ => (π : ℂ) ^ (-(a : ℂ) / 2 + v * (-I / 2)) *
        Gamma (((a / 2 : ℝ) : ℂ) + ((0 + v * (1 / 2) : ℝ) : ℂ) * I) := by
    funext v
    rw [Gammaℝ_def]
    push_cast
    congr 2 <;> ring
  rw [he]
  exact hπ.mul hg

theorem gammaComplex (hu : Measurable u) (hb : PolynomialBound p u) (a : ℝ) :
    ScalarPhase p u (fun v => Gammaℂ ((a : ℂ) + v * I)) := by
  have hπ := cpow p hu (z := (2 * π : ℂ))
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) (-(a : ℂ)) (-I)
  simpa only [Gammaℂ_def, neg_add, mul_neg] using
    ((const p u 2).mul hπ).mul (gamma hu hb a)

end ScalarPhase

namespace ChamberSplitting

open OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set X} {a : Submodule ℝ E} {P : Finset E} {q : Factors E} {z : X → E}

theorem PhaseFactors.of_conjugate (h : ∀ α ∈ P, ∃ f : ℝ → ℂ,
    ScalarPhase p (fun x => coord a (z x) α) f ∧
    ∀ x ∈ s, let b := coord a (z x) α
             f b ≠ 0 ∧ ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
               ∀ᶠ v in 𝓝 b, q.pos α v = c * f v ∧ q.neg α v = d * conj (f v)) :
    PhaseFactors p s a P q z := by
  intro α hα
  obtain ⟨f, ⟨g, hg, hf⟩, he⟩ := h α hα
  refine ⟨g, hg, fun x hx => ?_⟩
  obtain ⟨hn, c, d, hc, hd, heq⟩ := he x hx
  have ha := (hf _ hn).1
  have hconj := (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp ha
  have hp := heq.self_of_nhds
  refine ⟨((analyticAt_const (v := c)).mul ha).congr ?_, ?_,
    ((analyticAt_const (v := d)).mul hconj).congr ?_, ?_,
    d / c, div_ne_zero hd hc, ?_⟩
  · exact heq.mono fun v hv => hv.1.symm
  · rw [hp.1]
    exact mul_ne_zero hc hn
  · exact heq.mono fun v hv => hv.2.symm
  · rw [hp.2]
    exact mul_ne_zero hd ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn)
  · filter_upwards [heq, ha.continuousAt.eventually_ne hn] with v h₁ h₂
    rw [h₁.1, h₁.2, mul_div_mul_comm, (hf v h₂).2]

end ChamberSplitting
end Langlands.TraceFormula.Ordinary
