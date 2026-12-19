import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization
import Langlands.TraceFormula.SmoothingEigenspaceHilbertSum
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Fourier.Inversion

/-!
# The Fourier coefficient at `X = 0` of the selected traces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, X.5.1: the discrete part
of the trace formula is the Fourier coefficient at `X = 0` of `λ ↦ tr π_disc,ν,λ(c^V)(f)`.
For a representation of `G¹` extended trivially to `G¹ × 𝔞`, this file proves that the Fourier
coefficient at `X` of the operators `π_λ(f)`, and of their traces on a closed subspace, is the
operator (trace) of the slice `f(·, X)`, and at `X = 0` the value at `λ = 0` of the normalized
test `f(·, 0) ⊗ b` with `∫ b = 1`.
-/

noncomputable section

open MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped FourierTransform RealInnerProductSpace

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uV uH uI

section HeightFourier

variable {G : Type uG} [MeasurableSpace G]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform of a test on `G¹ × 𝔞` in the height variable:
`f̂(p, g) = ∫_𝔞 e(-⟪a, p⟫) f(g, a) da`. -/
def heightFourier (f : G × V → ℂ) (p : V) (g : G) : ℂ :=
  𝓕 (fun a => f (g, a)) p

omit [MeasurableSpace G] in
theorem heightFourier_apply (f : G × V → ℂ) (p : V) (g : G) :
    heightFourier f p g = ∫ a, (𝐞 (-⟪a, p⟫) : ℂ) * f (g, a) := by
  rw [heightFourier, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul]

/-- The twist of a test on `G¹ × 𝔞` by the height character `e(-⟪a, p⟫)` is integrable. -/
theorem integrable_heightTwist (μ : Measure G) {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume)) (p : V) :
    Integrable (fun z : G × V => (𝐞 (-⟪z.2, p⟫) : ℂ) * f z) (μ.prod volume) := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · refine AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable
    exact (Continuous.aestronglyMeasurable (μ := volume)
      (f := fun a : V => (𝐞 (-⟪a, p⟫) : ℂ)) (by fun_prop)).comp_snd
  · rw [norm_mul, Circle.norm_coe, one_mul]

/-- The height Fourier transform of an integrable test is integrable on `G¹`. -/
theorem integrable_heightFourier (μ : Measure G) [SFinite μ] {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume)) (p : V) : Integrable (heightFourier f p) μ := by
  have h := (integrable_heightTwist μ hf p).integral_prod_left
  refine h.congr (Filter.Eventually.of_forall fun g => ?_)
  rw [heightFourier_apply]

/-- **Fourier inversion along the height, at the level of functions.** If the height Fourier
transform is integrable on `G¹ × 𝔞` and `f(g, ·)` is continuous at `X` for almost every `g`,
then the inverse Fourier transform at `X` recovers the slice `g ↦ f(g, X)`. -/
theorem integral_fourierChar_mul_heightFourier_ae (μ : Measure G) [SFinite μ]
    {f : G × V → ℂ} (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume)) {X : V}
    (hX : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) X) :
    ∀ᵐ g ∂μ, ∫ p, (𝐞 ⟪p, X⟫ : ℂ) * heightFourier f p g = f (g, X) := by
  filter_upwards [hf.prod_right_ae, hF.prod_right_ae, hX] with g h1 h2 h3
  have h := h1.fourierInv_fourier_eq h2 h3
  rw [Real.fourierInv_eq] at h
  simpa only [Circle.smul_def, smul_eq_mul, heightFourier] using h

/-- The slice at `X` of a test whose height Fourier transform is integrable on `G¹ × 𝔞`. -/
theorem integrable_slice (μ : Measure G) [SFinite μ] {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume)) {X : V}
    (hX : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) X) :
    Integrable (fun g => f (g, X)) μ := by
  have h : Integrable (fun z : G × V => (𝐞 ⟪z.2, X⟫ : ℂ) * heightFourier f z.2 z.1)
      (μ.prod volume) := by
    refine hF.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine AEStronglyMeasurable.mul ?_ hF.aestronglyMeasurable
      exact (Continuous.aestronglyMeasurable (μ := volume)
        (f := fun a : V => (𝐞 ⟪a, X⟫ : ℂ)) (by fun_prop)).comp_snd
    · rw [norm_mul, Circle.norm_coe, one_mul]
  exact h.integral_prod_left.congr (integral_fourierChar_mul_heightFourier_ae μ hf hF hX)

omit [MeasurableSpace G] in
/-- The height Fourier transform of a split test `h ⊗ b` is `𝓕 b(p) h`. -/
theorem heightFourier_mul (h : G → ℂ) (b : V → ℂ) (p : V) (g : G) :
    heightFourier (fun z : G × V => h z.1 * b z.2) p g = 𝓕 b p * h g := by
  rw [heightFourier_apply, Real.fourier_eq, mul_comm _ (h g), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- The Fourier transform at `0` is the total integral. -/
theorem fourier_zero (b : V → ℂ) : 𝓕 b 0 = ∫ a, b a := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]

end HeightFourier

section IntegratedAction

variable {G : Type uG} [Group G] [MeasurableSpace G] (μ : Measure G) [SFinite μ]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)

omit [MeasurableSpace G] [CompleteSpace H] in
/-- The bounded operators of a norm-preserving representation preserve norms. -/
theorem norm_boundedAction (g : G) (x : H) : ‖boundedAction ρ hρ g x‖ = ‖x‖ := by
  rw [boundedAction_apply, hρ]

omit [SFinite μ] [CompleteSpace H] in
include hm in
/-- The orbits of the bounded operators are those of `ρ`. -/
theorem aestronglyMeasurable_boundedAction (x : H) :
    AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ :=
  (hm x).congr (Filter.Eventually.of_forall fun g => (boundedAction_apply ρ hρ g x).symm)

omit [SFinite μ] in
/-- The integrated operator `ρ(f) = ∫ f(g) ρ(g) dg` of a norm-preserving representation. -/
def integratedOperator (f : G → ℂ) (hf : Integrable f μ) : H →L[ℂ] H :=
  integratedIsometricAction μ (boundedAction ρ hρ) (norm_boundedAction hρ)
    (aestronglyMeasurable_boundedAction μ hρ hm) f hf

omit [SFinite μ] in
theorem integratedOperator_apply (f : G → ℂ) (hf : Integrable f μ) (y : H) :
    integratedOperator μ hρ hm f hf y = ∫ g, f g • ρ g y ∂μ := by
  simp only [integratedOperator, integratedIsometricAction_apply, boundedAction_apply]

/-- The operator `π_λ(f)` of the height character `λ = e(-⟪·, p⟫)` for a test `f` on `G¹ × 𝔞`
and a representation `ρ` of `G¹` (extended trivially along `𝔞`): the integrated operator of `ρ`
at the height Fourier transform `f̂(p, ·)`. -/
def heightTwistedOperator {f : G × V → ℂ} (hf : Integrable f (μ.prod volume)) (p : V) :
    H →L[ℂ] H :=
  integratedOperator μ hρ hm (heightFourier f p) (integrable_heightFourier μ hf p)

theorem heightTwistedOperator_apply {f : G × V → ℂ} (hf : Integrable f (μ.prod volume)) (p : V)
    (y : H) : heightTwistedOperator μ hρ hm hf p y = ∫ g, heightFourier f p g • ρ g y ∂μ :=
  integratedOperator_apply μ hρ hm _ _ y

omit [CompleteSpace H] in
include hρ hm in
/-- The weighted orbit integrand on `𝔞* × G¹` is integrable for a unimodular continuous weight. -/
theorem integrable_weight_smul_heightFourier {f : G × V → ℂ}
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume))
    (w : V → ℂ) (hw : Continuous w) (hw1 : ∀ p, ‖w p‖ = 1) (y : H) :
    Integrable (fun z : V × G => w z.1 • (heightFourier f z.1 z.2 • ρ z.2 y))
      (volume.prod μ) := by
  have hs := hF.swap
  refine (hs.norm.mul_const ‖y‖).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (hw.aestronglyMeasurable.comp_fst).smul
      (hs.aestronglyMeasurable.smul (hm y).comp_snd)
  · simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, norm_smul, hw1, hρ, one_mul]
    exact le_rfl

/-- The weighted height-twisted operators are integrable over `𝔞*`. -/
theorem integrable_weight_smul_heightTwistedOperator {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume))
    (w : V → ℂ) (hw : Continuous w) (hw1 : ∀ p, ‖w p‖ = 1) (y : H) :
    Integrable (fun p => w p • heightTwistedOperator μ hρ hm hf p y) volume := by
  refine (integrable_weight_smul_heightFourier μ hρ hm hF w hw hw1 y).integral_prod_left.congr
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [heightTwistedOperator_apply]
  exact integral_smul (w p) _

/-- **The Fourier coefficient at `X` of the height-twisted operators.** For a test `f` on
`G¹ × 𝔞` whose height Fourier transform is integrable and whose restriction to almost every
fibre is continuous at `X`,
`∫_{𝔞*} e(⟪p, X⟫) π_{λ_p}(f) y dp = ρ(f(·, X)) y`. -/
theorem integral_fourierChar_smul_heightTwistedOperator {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume)) {X : V}
    (hX : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) X) (y : H) :
    ∫ p, (𝐞 ⟪p, X⟫ : ℂ) • heightTwistedOperator μ hρ hm hf p y =
      integratedOperator μ hρ hm (fun g => f (g, X)) (integrable_slice μ hf hF hX) y := by
  have hI := integrable_weight_smul_heightFourier μ hρ hm hF (fun p => (𝐞 ⟪p, X⟫ : ℂ))
    (by fun_prop) (fun p => Circle.norm_coe _) y
  calc ∫ p, (𝐞 ⟪p, X⟫ : ℂ) • heightTwistedOperator μ hρ hm hf p y
      = ∫ p, ∫ g, (𝐞 ⟪p, X⟫ : ℂ) • (heightFourier f p g • ρ g y) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only [heightTwistedOperator_apply]
        exact (integral_smul _ _).symm
    _ = ∫ g, ∫ p, (𝐞 ⟪p, X⟫ : ℂ) • (heightFourier f p g • ρ g y) ∂volume ∂μ :=
        integral_integral_swap hI
    _ = ∫ g, f (g, X) • ρ g y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [integral_fourierChar_mul_heightFourier_ae μ hf hF hX] with g hg
        simp_rw [smul_smul]
        rw [integral_smul_const, hg]
    _ = _ := (integratedOperator_apply μ hρ hm _ _ y).symm

/-- The height-twisted operator of a split test `h ⊗ b` is `𝓕 b(p) ρ(h)`. -/
theorem heightTwistedOperator_mul {h : G → ℂ} (hh : Integrable h μ) {b : V → ℂ}
    (hb : Integrable b volume) (p : V) :
    heightTwistedOperator μ hρ hm (hh.mul_prod hb) p =
      𝓕 b p • integratedOperator μ hρ hm h hh := by
  ext y
  rw [heightTwistedOperator_apply, smul_apply, integratedOperator_apply,
    ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [heightFourier_mul, mul_smul]

/-- **The Fourier coefficient at `X = 0` is the value at `λ = 0` of a normalized test.** If
`b` on `𝔞` has total integral `1`, then the Fourier coefficient at `0` of `p ↦ π_{λ_p}(f)` is
the untwisted operator of the normalized test `f⁰ = f(·, 0) ⊗ b`. -/
theorem integral_heightTwistedOperator_eq_normalized {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume))
    (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) 0) {b : V → ℂ} (hb : Integrable b volume)
    (hb1 : ∫ a, b a = 1) (y : H) :
    ∫ p, heightTwistedOperator μ hρ hm hf p y =
      heightTwistedOperator μ hρ hm ((integrable_slice μ hf hF h0).mul_prod hb) 0 y := by
  have h := integral_fourierChar_smul_heightTwistedOperator μ hρ hm hf hF h0 y
  simp only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_smul] at h
  have h2 := heightTwistedOperator_mul μ hρ hm (integrable_slice μ hf hF h0) hb 0
  rw [fourier_zero, hb1, one_smul] at h2
  rw [h]
  exact (congrArg (fun T : H →L[ℂ] H => T y) h2).symm

/-- The normalized test `f(·, 0) ⊗ b` with `∫ b = 1` has, at `λ = 0`, the operator of the
slice `f(·, 0)`. -/
theorem heightTwistedOperator_normalized_zero {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume))
    (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) 0) {b : V → ℂ} (hb : Integrable b volume)
    (hb1 : ∫ a, b a = 1) :
    heightTwistedOperator μ hρ hm ((integrable_slice μ hf hF h0).mul_prod hb) 0 =
      integratedOperator μ hρ hm (fun g => f (g, 0)) (integrable_slice μ hf hF h0) := by
  have h2 := heightTwistedOperator_mul μ hρ hm (integrable_slice μ hf hF h0) hb 0
  rw [fourier_zero, hb1, one_smul] at h2
  exact h2

omit [SFinite μ] [CompleteSpace H] in
/-- The diagonal coefficients of an orthogonal compression. -/
theorem inner_summandCompression (W : Submodule ℂ H) [CompleteSpace W] (A : H →L[ℂ] H)
    (w : W) : inner ℂ w (summandCompression W A w) = inner ℂ (w : H) (A w) := by
  simp [summandCompression]

/-- **The Fourier coefficient at `X` of the selected traces.** Let `W` be a closed subspace (for
instance the closure of the selected isotypic parts) with a countable Hilbert basis `b`, and `U`
a bounded operator (the twist). If every compressed operator `P_W π_{λ_p}(f) U` and
`P_W ρ(f(·, X)) U` is trace class and the diagonal coefficients are dominated,
`∑_i ∫ |⟪b_i, π_{λ_p}(f) U b_i⟫| dp < ∞`, then
`∫_{𝔞*} e(⟪p, X⟫) tr(P_W π_{λ_p}(f) U) dp = tr(P_W ρ(f(·, X)) U)`. -/
theorem integral_fourierChar_mul_operatorTrace {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume)) {X : V}
    (hX : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) X)
    (W : Submodule ℂ H) [CompleteSpace W] (U : H →L[ℂ] H)
    {ι : Type uI} [Countable ι] (b : HilbertBasis ι ℂ W)
    (hT : ∀ p, IsTraceClass (summandCompression W (heightTwistedOperator μ hρ hm hf p ∘L U)))
    (hTX : IsTraceClass (summandCompression W
      (integratedOperator μ hρ hm (fun g => f (g, X)) (integrable_slice μ hf hF hX) ∘L U)))
    (hsum : Summable fun i =>
      ∫ p, ‖inner ℂ (b i : H) (heightTwistedOperator μ hρ hm hf p (U (b i)))‖) :
    ∫ p, (𝐞 ⟪p, X⟫ : ℂ) *
        operatorTrace (summandCompression W (heightTwistedOperator μ hρ hm hf p ∘L U)) =
      operatorTrace (summandCompression W
        (integratedOperator μ hρ hm (fun g => f (g, X)) (integrable_slice μ hf hF hX) ∘L U)) := by
  have hp : ∀ p, operatorTrace (summandCompression W (heightTwistedOperator μ hρ hm hf p ∘L U)) =
      ∑' i, inner ℂ (b i : H) (heightTwistedOperator μ hρ hm hf p (U (b i))) := fun p => by
    rw [(operatorTraceBasis W _ ι b (hT p)).2, traceIn]
    simp only [inner_summandCompression, ContinuousLinearMap.comp_apply]
  rw [(operatorTraceBasis W _ ι b hTX).2, traceIn]
  simp only [inner_summandCompression, ContinuousLinearMap.comp_apply]
  simp_rw [hp, ← tsum_mul_left]
  have hw (y : H) := integrable_weight_smul_heightTwistedOperator μ hρ hm hf hF
    (fun p => (𝐞 ⟪p, X⟫ : ℂ)) (by fun_prop) (fun p => Circle.norm_coe _) y
  have hint : ∀ i, Integrable (fun p => (𝐞 ⟪p, X⟫ : ℂ) *
      inner ℂ (b i : H) (heightTwistedOperator μ hρ hm hf p (U (b i)))) volume := fun i =>
    ((hw (U (b i))).const_inner (b i : H)).congr
      (Filter.Eventually.of_forall fun p => by simp only [inner_smul_right])
  rw [← integral_tsum_of_summable_integral_norm hint ?_]
  · refine tsum_congr fun i => ?_
    rw [← integral_fourierChar_smul_heightTwistedOperator μ hρ hm hf hF hX,
      ← integral_inner (hw (U (b i)))]
    simp only [inner_smul_right]
  · simpa only [norm_mul, Circle.norm_coe, one_mul] using hsum

/-- **The Fourier coefficient at `X = 0` of the selected traces is the selected trace of the
normalized test at `λ = 0`.** Under the hypotheses of `integral_fourierChar_mul_operatorTrace` at
`X = 0`, and for `b` on `𝔞` with `∫ b = 1`,
`∫_{𝔞*} tr(P_W π_{λ_p}(f) U) dp = tr(P_W π_{λ = 0}(f(·, 0) ⊗ b) U)`. -/
theorem integral_operatorTrace_eq_normalized {f : G × V → ℂ}
    (hf : Integrable f (μ.prod volume))
    (hF : Integrable (fun z : G × V => heightFourier f z.2 z.1) (μ.prod volume))
    (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => f (g, a)) 0) {b : V → ℂ} (hb : Integrable b volume)
    (hb1 : ∫ a, b a = 1)
    (W : Submodule ℂ H) [CompleteSpace W] (U : H →L[ℂ] H)
    {ι : Type uI} [Countable ι] (e : HilbertBasis ι ℂ W)
    (hT : ∀ p, IsTraceClass (summandCompression W (heightTwistedOperator μ hρ hm hf p ∘L U)))
    (hT0 : IsTraceClass (summandCompression W
      (heightTwistedOperator μ hρ hm ((integrable_slice μ hf hF h0).mul_prod hb) 0 ∘L U)))
    (hsum : Summable fun i =>
      ∫ p, ‖inner ℂ (e i : H) (heightTwistedOperator μ hρ hm hf p (U (e i)))‖) :
    ∫ p, operatorTrace (summandCompression W (heightTwistedOperator μ hρ hm hf p ∘L U)) =
      operatorTrace (summandCompression W
        (heightTwistedOperator μ hρ hm ((integrable_slice μ hf hF h0).mul_prod hb) 0 ∘L U)) := by
  rw [heightTwistedOperator_normalized_zero μ hρ hm hf hF h0 hb hb1] at hT0 ⊢
  have h := integral_fourierChar_mul_operatorTrace μ hρ hm hf hF h0 W U e hT hT0 hsum
  simpa only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_mul] using h

end IntegratedAction

section ProductGroup

variable {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The height character `λ_p(g, a) = e(-⟪a, p⟫)` of `G¹ × 𝔞`, with `𝔞` written
multiplicatively. -/
def heightCharacter (G : Type uG) [Group G] (p : V) : G × Multiplicative V →* Circle where
  toFun z := 𝐞 (-⟪Multiplicative.toAdd z.2, p⟫)
  map_one' := by simp
  map_mul' z w := by
    simp only [Prod.snd_mul, toAdd_mul, inner_add_left, neg_add, AddChar.map_add_eq_mul]

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The extension of a representation of `G¹` to `G¹ × 𝔞`, trivial on `𝔞`. -/
def heightTrivialExtension (ρ : Representation ℂ G H) :
    Representation ℂ (G × Multiplicative V) H :=
  ρ.comp (MonoidHom.fst G (Multiplicative V))

omit [InnerProductSpace ℝ V] in
theorem heightTrivialExtension_apply (ρ : Representation ℂ G H) (z : G × Multiplicative V)
    (x : H) : heightTrivialExtension ρ z x = ρ z.1 x :=
  rfl

omit [InnerProductSpace ℝ V] in
theorem norm_heightTrivialExtension {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (z : G × Multiplicative V) (x : H) : ‖heightTrivialExtension ρ z x‖ = ‖x‖ :=
  hρ z.1 x

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The σ-algebra of `𝔞` on its multiplicative copy. -/
abbrev heightMeasurableSpace : MeasurableSpace (Multiplicative V) := ‹MeasurableSpace V›

attribute [local instance] heightMeasurableSpace

/-- `𝔞` and its multiplicative copy as measurable spaces. -/
def heightMeasurableEquiv : V ≃ᵐ Multiplicative V where
  toEquiv := Multiplicative.ofAdd
  measurable_toFun := fun _ hs => hs
  measurable_invFun := fun _ hs => hs

variable [MeasurableSpace G]

variable (G) in
/-- The coordinates `(g, a) ↦ (g, a)` of `G¹ × 𝔞`. -/
def heightCoordinates : G × V ≃ᵐ G × Multiplicative V :=
  (MeasurableEquiv.refl G).prodCongr heightMeasurableEquiv

variable (μ : Measure G) [SFinite μ]

/-- The measure `dg da` on `G¹ × 𝔞`: the image of `μ × volume` in the group coordinates. -/
def heightProductMeasure : Measure (G × Multiplicative V) :=
  (μ.prod volume).map (heightCoordinates G)

variable [CompleteSpace H] {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)

include hm in
omit [SFinite μ] [CompleteSpace H] in
/-- The orbits of the twist of the trivial extension by a height character are measurable. -/
theorem aestronglyMeasurable_heightCharacter (p : V) (x : H) :
    AEStronglyMeasurable
      (fun z => characterTwist (heightTrivialExtension ρ) (heightCharacter G p) z x)
      (heightProductMeasure μ) := by
  rw [heightProductMeasure,
    (heightCoordinates G).measurableEmbedding.aestronglyMeasurable_map_iff]
  have h : ((fun z => characterTwist (heightTrivialExtension ρ) (heightCharacter G p) z x) ∘
      heightCoordinates G) = fun z : G × V => (𝐞 (-⟪z.2, p⟫) : ℂ) • ρ z.1 x := by
    ext z
    rfl
  rw [h]
  exact (Continuous.aestronglyMeasurable (μ := volume)
    (f := fun a : V => (𝐞 (-⟪a, p⟫) : ℂ)) (by fun_prop)).comp_snd.smul (hm x).comp_fst

/-- **The height-twisted operator is the integrated operator of the twisted representation.**
For the representation `ρ` of `G¹` extended trivially to `G¹ × 𝔞` and twisted by the height
character `λ_p`, the integrated operator at a test `F` on `G¹ × 𝔞` is the operator of `ρ` at
the height Fourier transform of `F`. -/
theorem integratedOperator_heightCharacter (p : V) {F : G × Multiplicative V → ℂ}
    (hF : Integrable F (heightProductMeasure μ)) :
    integratedOperator (heightProductMeasure μ)
        (norm_characterTwist (norm_heightTrivialExtension hρ) (heightCharacter G p))
        (aestronglyMeasurable_heightCharacter μ hm p) F hF =
      heightTwistedOperator μ hρ hm ((integrable_map_equiv (heightCoordinates G) F).1 hF) p := by
  ext y
  have hF' := (integrable_map_equiv (heightCoordinates G) F).1 hF
  have hm' := ((heightCoordinates G).measurableEmbedding.aestronglyMeasurable_map_iff).1
    (aestronglyMeasurable_heightCharacter μ hm p y)
  have hI : Integrable (fun z : G × V => F (heightCoordinates G z) •
      characterTwist (heightTrivialExtension ρ) (heightCharacter G p)
        (heightCoordinates G z) y) (μ.prod volume) := by
    refine (hF'.norm.mul_const ‖y‖).mono' (hF'.aestronglyMeasurable.smul hm')
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, norm_characterTwist (norm_heightTrivialExtension hρ)]
    rfl
  rw [integratedOperator_apply, heightTwistedOperator_apply, heightProductMeasure,
    integral_map_equiv, integral_prod _ hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [heightFourier_apply, ← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [characterTwist_apply, heightTrivialExtension_apply, smul_smul, Function.comp_apply]
  rw [mul_comm]
  rfl

end ProductGroup

end Langlands.TraceFormula.TwistedDiscrete
