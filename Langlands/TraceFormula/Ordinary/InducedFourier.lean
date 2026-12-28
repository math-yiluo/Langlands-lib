import Langlands.TraceFormula.Ordinary.AnalyticInduction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Analytic dependence on relative unitary twists -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary

section Fourier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u d : X → ℂ}

/-- An integrable amplitude times an exponential of bounded frequency gives
an entire function. Only frequencies on the support of the amplitude matter. -/
theorem differentiable_integral_exp (hu : Integrable u μ) (hd : Measurable d)
    {B : ℝ} (hb : ∀ᵐ a ∂μ, u a ≠ 0 → ‖d a‖ ≤ B) :
    Differentiable ℂ (fun z : ℂ => ∫ a, u a * Complex.exp (z * d a) ∂μ) := by
  intro z
  let F := fun (w : ℂ) a => u a * Complex.exp (w * d a)
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    hu.aestronglyMeasurable.mul (show Measurable (fun a => Complex.exp (w * d a)) by
      fun_prop).aestronglyMeasurable
  let C := Real.exp ((‖z‖ + 1) * B)
  have hn (a : X) (ha : u a ≠ 0 → ‖d a‖ ≤ B) (w : ℂ) (hw : w ∈ Metric.closedBall z 1) :
      ‖F w a‖ ≤ ‖u a‖ * C := by
    dsimp only [F, C]
    by_cases h : u a = 0
    · simp [h]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_le_of_mem_closedBall hw) (ha h) (norm_nonneg _) (by positivity)
  have hi : Integrable (F z) μ := (hu.norm.mul_const C).mono' (hm z) <|
    hb.mono fun a ha => hn a ha z (Metric.mem_closedBall_self zero_le_one)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun w a => F w a * d a) (bound := fun a => ‖u a‖ * C * B)
    (Metric.closedBall_mem_nhds z zero_lt_one) (.of_forall hm) hi
    ((hm z).mul hd.aestronglyMeasurable) ?_ ((hu.norm.mul_const C).mul_const B) ?_).2.differentiableAt
  · filter_upwards [hb] with a ha w hw
    by_cases h : u a = 0
    · simp [F, h]
    rw [norm_mul]
    exact mul_le_mul (hn a ha w hw) (ha h) (norm_nonneg _) (by unfold C; positivity)
  · refine ae_of_all μ fun a w _ => ?_
    simpa only [F, one_mul, mul_assoc] using
      (((hasDerivAt_id' w).mul_const (d a)).cexp.const_mul (u a))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fourier testing of an integrable amplitude in height coordinates. The
height includes the scaling and sign of the chosen pairing. -/
def heightIntegral (μ : Measure X) (u : X → ℂ) (p : X → E) (x : E) : ℂ :=
  ∫ a, u a * Complex.exp (↑⟪x, p a⟫ * Complex.I) ∂μ

variable [MeasurableSpace E] [BorelSpace E] {p : X → E}

theorem analyticOnLines_heightIntegral (hu : Integrable u μ) (hp : Measurable p)
    {R : ℝ} (hb : ∀ᵐ a ∂μ, u a ≠ 0 → ‖p a‖ ≤ R) :
    AnalyticOnLines (heightIntegral μ u p) := by
  let v := fun (x : E) a => u a * Complex.exp (↑⟪x, p a⟫ * Complex.I)
  have hm (x : E) : AEStronglyMeasurable (v x) μ :=
    hu.aestronglyMeasurable.mul ((show Continuous (fun b => Complex.exp (↑⟪x, b⟫ * Complex.I))
      by fun_prop).measurable.comp hp).aestronglyMeasurable
  have hn (x : E) : ∀ᵐ a ∂μ, ‖v x a‖ ≤ ‖u a‖ := ae_of_all μ fun a => by
    simp only [v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  refine ⟨continuous_of_dominated hm hn hu.norm (ae_of_all μ fun a => by fun_prop), ?_⟩
  intro x y
  let d := fun a => ↑⟪y, p a⟫ * Complex.I
  have hd : Measurable d := (show Continuous (fun b => ↑⟪y, b⟫ * Complex.I) by
    fun_prop).measurable.comp hp
  have hv : Integrable (v x) μ := hu.norm.mono' (hm x) (hn x)
  have hbd : ∀ᵐ a ∂μ, v x a ≠ 0 → ‖d a‖ ≤ ‖y‖ * R := by
    filter_upwards [hb] with a ha h
    have hne : u a ≠ 0 := fun he => h (by simp [v, he])
    simp only [d, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ha hne) (norm_nonneg _))
  have hdiff := differentiable_integral_exp hv hd hbd
  have he : (fun r : ℝ => heightIntegral μ u p (x + r • y)) =
      fun r : ℝ => ∫ a, v x a * Complex.exp (r * d a) ∂μ := by
    funext r
    simp only [heightIntegral, inner_add_left, real_inner_smul_left, Complex.ofReal_add,
      Complex.ofReal_mul, add_mul, Complex.exp_add, d, v, mul_assoc]
  rw [he]
  intro r _
  exact (hdiff.analyticAt r).restrictScalars.comp (Complex.ofRealCLM.analyticAt r)

theorem analyticOnLines_compact [TopologicalSpace X] [BorelSpace X] (hu : Integrable u μ)
    (hc : HasCompactSupport u) (hp : Continuous p) :
    AnalyticOnLines (heightIntegral μ u p) := by
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn hp.continuousOn
  exact analyticOnLines_heightIntegral hu hp.measurable (R := R) <| ae_of_all μ fun a ha =>
    hR a (subset_tsupport u ha)

end Fourier

namespace LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) {N : S.Levi}

/-- The test values of the induced character are Fourier integrals with
bounded heights on the support, including at exceptional twists. -/
def FourierCharacters (Θ : L.Rep N → L.Tests N → ℂ) : Prop :=
  ∀ K (k : K ≤ N) (σ : P.disc K) (f : L.Tests N),
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (u : X → ℂ)
      (p : X → ↥(D.a K ⊓ (D.a N)ᗮ)) (R : ℝ),
      Integrable u μ ∧ Measurable p ∧ (∀ᵐ a ∂μ, u a ≠ 0 → ‖p a‖ ≤ R) ∧
        D.inducedCharacter Θ k σ f = heightIntegral μ u p

variable {D} {Θ : L.Rep N → L.Tests N → ℂ}

theorem FourierCharacters.analytic (hc : D.FourierCharacters Θ)
    (K : S.Levi) (k : K ≤ N) (σ : P.disc K) (f : L.Tests N) :
    AnalyticOnLines (D.inducedCharacter Θ k σ f) := by
  obtain ⟨X,m,μ,u,p,R,hu,hp,hb,he⟩ := hc K k σ f
  rw [he]
  exact analyticOnLines_heightIntegral hu hp hb

theorem WeylInduction.separation_of_fourier
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {M : S.Levi} {h : M ≤ N} {ρ : P.disc M}
    {W : D.WeylInduction h ρ} {A : D.AffineParameters N V}
    (hc : D.FourierCharacters Θ) (hi : W.Identifies A Θ) : W.Separation A :=
  separation_of_characters hc.analytic hi

end LeviInputs.Level.OutsideData
end Langlands.TraceFormula.Ordinary
