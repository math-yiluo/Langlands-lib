import Langlands.TraceFormula.Ordinary.CirclePhase

/-! # The regular set of a local normalizing factor -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory
open scoped Topology Real

namespace Langlands.TraceFormula.Ordinary

/-- A one-variable normalizing factor with isolated exceptional points and
controlled phase on polynomially bounded real coordinates. -/
structure RegularScalar (f : ℝ → ℂ) : Prop where
  punctured : ∀ t : ℝ, ∀ᶠ v in 𝓝[≠] t, f v ≠ 0
  phase : ∀ {X Y : Type} [MeasurableSpace X] [NormedAddCommGroup Y]
    {p : X → Y} {u : X → ℝ}, Measurable u → PolynomialBound p u → ScalarPhase p u f

namespace RegularScalar

variable {f g : ℝ → ℂ}

theorem countable (h : RegularScalar f) : Set.Countable {v | f v = 0} := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine isDiscrete_iff_nhdsNE.mpr fun v _ => ?_
  rw [inf_principal_eq_bot]
  exact h.punctured v

theorem ae (h : RegularScalar f) : ∀ᵐ v : ℝ, f v ≠ 0 := by
  rw [ae_iff]
  simpa using h.countable.measure_zero volume

theorem open_regular (h : RegularScalar f) : IsOpen {v | f v ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
  filter_upwards [eventually_nhdsWithin_iff.mp (h.punctured v)] with t ht
  by_cases he : t = v
  · exact he.symm ▸ hv
  · exact ht he

theorem const {z : ℂ} (hz : z ≠ 0) : RegularScalar (fun _ => z) :=
  ⟨fun _ => Eventually.of_forall fun _ => hz, fun _ _ => ScalarPhase.const _ _ z⟩

theorem mul (hf : RegularScalar f) (hg : RegularScalar g) :
    RegularScalar (fun v => f v * g v) where
  punctured t := ((hf.punctured t).and (hg.punctured t)).mono fun _ h => mul_ne_zero h.1 h.2
  phase hu hb := (hf.phase hu hb).mul (hg.phase hu hb)

theorem inv (hf : RegularScalar f) : RegularScalar (fun v => (f v)⁻¹) where
  punctured t := (hf.punctured t).mono fun _ h => inv_ne_zero h
  phase hu hb := (hf.phase hu hb).inv

theorem div (hf : RegularScalar f) (hg : RegularScalar g) :
    RegularScalar (fun v => f v / g v) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, RegularScalar (f i)) : RegularScalar (fun v => ∏ i ∈ s, f i v) where
  punctured t := ((eventually_all_finset s).mpr fun i hi => (h i hi).punctured t).mono
    fun _ hv => Finset.prod_ne_zero_iff.mpr hv
  phase hu hb := ScalarPhase.prod s f fun i hi => (h i hi).phase hu hb

theorem affine (hf : RegularScalar f) (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    RegularScalar (fun v => f (b + v * c)) where
  punctured t := by
    have ht := ((hasDerivAt_id t).mul_const c).const_add b
    exact (ht.tendsto_nhdsNE (by simpa using hc)).eventually (hf.punctured _)
  phase hu hb := ScalarPhase.affine (hf.phase (measurable_const.add (hu.mul measurable_const))
    ((PolynomialBound.const _ _).add (hb.mul (PolynomialBound.const _ _))))

theorem exponential (w : ℂ) : RegularScalar (fun v => exp (v * w)) where
  punctured _ := Eventually.of_forall fun _ => exp_ne_zero _
  phase hu _ := ScalarPhase.exponential _ hu w

theorem cpow {z : ℂ} (hz : z ≠ 0) (b c : ℂ) : RegularScalar (fun v => z ^ (b + v * c)) where
  punctured _ := Eventually.of_forall fun _ => cpow_ne_zero_iff.mpr (.inl hz)
  phase hu _ := ScalarPhase.cpow _ hu hz b c

private theorem punctured_ne (t : ℝ) : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    exact self_mem_nhdsWithin
  · exact eventually_ne_nhdsWithin ht

theorem gamma (a : ℝ) : RegularScalar (fun v => Gamma ((a : ℂ) + v * I)) where
  punctured t := (punctured_ne t).mono fun _ hv => Gamma_ne_zero fun _ he =>
    hv (by simpa using congrArg im he)
  phase hu hb := ScalarPhase.gamma hu hb a

theorem gammaReal (a : ℝ) : RegularScalar (fun v => Gammaℝ ((a : ℂ) + v * I)) where
  punctured t := by
    filter_upwards [punctured_ne t] with v hv he
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp he
    exact hv (by simpa using congrArg im hn)
  phase hu hb := ScalarPhase.gammaReal hu hb a

theorem gammaComplex (a : ℝ) : RegularScalar (fun v => Gammaℂ ((a : ℂ) + v * I)) where
  punctured t := by
    filter_upwards [(gamma a).punctured t] with v hv
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (.inl
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))) hv
  phase hu hb := ScalarPhase.gammaComplex hu hb a

theorem circlePolynomial {c : ℝ} (hc : c ≠ 0) {P : Polynomial ℂ} (hp : P ≠ 0) :
    RegularScalar (fun v => P.eval (circleTwist c v)) where
  punctured t := by
    have h : ∀ᶠ z in 𝓝[≠] circleTwist c t, P.eval z ≠ 0 := by
      by_contra! he
      have ha : AnalyticOnNhd ℂ (fun z => P.eval z) Set.univ := AnalyticOnNhd.eval_polynomial _
      have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ _) he
      exact hp (P.zero_of_eval_zero fun z => hz (Set.mem_univ z))
    have ht := (((hasDerivAt_id t).ofReal_comp).mul_const ((c : ℂ) * I)).cexp
    exact (ht.tendsto_nhdsNE (mul_ne_zero (exp_ne_zero _)
      (mul_ne_zero (by simp) (mul_ne_zero (ofReal_ne_zero.mpr hc) I_ne_zero)))).eventually h
  phase hu _ := ScalarPhase.circlePolynomial _ hu c P

theorem circle {c : ℝ} (hc : c ≠ 0) {r : RatFunc ℂ} (hr : r ≠ 0) :
    RegularScalar (circleFactor r c) :=
  (circlePolynomial hc (RatFunc.num_ne_zero hr)).div (circlePolynomial hc r.denom_ne_zero)

end RegularScalar
end Langlands.TraceFormula.Ordinary
