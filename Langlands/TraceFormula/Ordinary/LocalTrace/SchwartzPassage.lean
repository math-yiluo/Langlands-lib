import Langlands.TraceFormula.Ordinary.LocalTrace.Invariant
import Langlands.TraceFormula.Ordinary.FinitePlace

/-! # Extending the two local expansions from Hecke to Schwartz tests

The extension uses the topology of each `TestModel` and continuity with values in
`L¹` for individual summands. The integrability required after invariantization
follows by induction over the proper Levi subgroups. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical

universe u v w z
namespace Langlands.TraceFormula.Ordinary.LocalTrace

section Integral

variable {X : Type v} [TopologicalSpace X] {A : Type w} [MeasurableSpace A]

/-- The family of densities `k f` has a continuous realization in `L¹(μ)`.
Agreement almost everywhere is required separately for each test. -/
def ContinuousDensity (μ : Measure A) (k : X → A → ℂ) : Prop :=
  ∃ T : X → A →₁[μ] ℂ, Continuous T ∧ ∀ f, (T f : A → ℂ) =ᵐ[μ] k f

variable {μ : Measure A} {k : X → A → ℂ}

theorem ContinuousDensity.integrable (h : ContinuousDensity μ k) (f : X) : Integrable (k f) μ := by
  obtain ⟨T, _, he⟩ := h
  exact (L1.integrable_coeFn (T f)).congr (he f)

theorem ContinuousDensity.continuous_integral (h : ContinuousDensity μ k) :
    Continuous (fun f => ∫ a, k f a ∂μ) := by
  obtain ⟨T, hc, he⟩ := h
  exact (MeasureTheory.continuous_integral.comp hc).congr fun f => integral_congr_ae (he f)

/-- A pointwise difference estimate with an integrable majorant gives continuity in `L¹`.
For linear families one can take `p f g` to be a continuous seminorm of `f - g`. -/
theorem ContinuousDensity.of_majorant [Zero X] {b : A → ℝ} (hb : Integrable b μ)
    (hm : ∀ f, AEStronglyMeasurable (k f) μ) (hz : k 0 = 0)
    (p : X → X → ℝ) (hp : ∀ f, ContinuousAt (fun g => p g f) f) (h0 : ∀ f, p f f = 0)
    (h : ∀ f g, ∀ᵐ a ∂μ, ‖k f a - k g a‖ ≤ p f g * b a) : ContinuousDensity μ k := by
  have hi (f : X) : Integrable (k f) μ := by
    apply (hb.const_mul (p f 0)).mono' (hm f)
    simpa only [hz, Pi.zero_apply, sub_zero] using h f 0
  refine ⟨fun f => (hi f).toL1 (k f), continuous_iff_continuousAt.mpr ?_,
    fun f => (hi f).coeFn_toL1⟩
  intro f
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hp f).tendsto.mul_const (∫ a, b a ∂μ)
  rw [h0, zero_mul] at ht
  refine squeeze_zero (fun g => norm_nonneg _) (fun g => ?_) ht
  change ‖(hi g).toL1 (k g) - (hi f).toL1 (k f)‖ ≤ p g f * ∫ a, b a ∂μ
  rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm ((hi g).sub (hi f)).aestronglyMeasurable,
    ← integral_const_mul]
  exact integral_mono_ae ((hi g).sub (hi f)).norm (hb.const_mul (p g f)) (h g f)

end Integral

variable {F : Type u} [Field F] {S : LeviSystem F}

/-- The invariant integrands are finite sums of integrable terms evaluated at descended tests. -/
theorem Geometric.integrable_of_orbital {D : Tests.{u,v} S} (G : Geometric.{u,v,w} D)
    (hi : ∀ L M, M ≤ L → ∀ f : D.Test L, MeasureTheory.Integrable (fun γ => G.orbital L M γ f) (G.μ M)) :
    G.Integrable := by
  intro M L
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    intro f hML
    have he (γ : G.Class M) := D.invariantAt_eq M (fun N g => G.orbital N M γ g) L f
    simp only [invariantOrbital, he, ite_eq_left hML]
    refine (hi L M hML f).sub (integrable_finsetSum _ fun N _ => ?_)
    by_cases h : N < L
    · simp only [dite_eq_left h]
      by_cases hMN : M ≤ N
      · exact ih N h _ hMN
      · change MeasureTheory.Integrable (fun γ => G.invariantOrbital M γ N (D.lift L N h f)) (G.μ M)
        simp only [G.invariantOrbital_of_not_le M _ N hMN]
        exact integrable_zero _ _ _
    · simp only [dite_eq_right h]
      exact integrable_zero _ _ _

/-- Two-copy Hecke and Schwartz models for the Levi subgroups, with a dense inclusion
acting identically on functions. A lift is a Schwartz test on the smaller product. -/
structure SchwartzData (S : LeviSystem F) where
  points : S.Levi → Type v
  hecke : ∀ L, TestModel (points L × points L)
  schwartz : ∀ L, TestModel (points L × points L)
  dense : ∀ L, (hecke L).DenseInclusion (schwartz L)
  rank : S.Levi → ℕ
  J : ∀ L, (schwartz L).Tests → ℂ
  lift : ∀ L M : S.Levi, M < L → (schwartz L).Tests → (schwartz M).Tests

namespace SchwartzData

variable (D : SchwartzData.{u,v} S)

/-- Underlying tests for the local trace formula. -/
def tests : Tests.{u,v} S where
  rank := D.rank
  Test L := (D.schwartz L).Tests
  J := D.J
  lift := D.lift

/-- Inclusion of the Hecke tests on two copies. -/
def embed (L : S.Levi) : (D.hecke L).Tests →L[ℂ] (D.schwartz L).Tests := (D.dense L).choose

theorem embed_apply (L : S.Levi) (f : (D.hecke L).Tests) (x : D.points L × D.points L) :
    D.embed L f x = f x := (D.dense L).choose_spec.1 f x

theorem denseRange (L : S.Levi) : DenseRange (D.embed L) := (D.dense L).choose_spec.2.2

theorem extend (L : S.Levi) {a b : (D.schwartz L).Tests → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ f, a (D.embed L f) = b (D.embed L f)) : a = b :=
  (D.denseRange L).equalizer ha hb (funext h)

variable (G : Geometric.{u,v,w} D.tests) (P : Spectral.{u,v,z} D.tests)

/-- `L¹` continuity of the weighted orbital integrals against the class measures. -/
def GeometricBounds : Prop := ∀ L M, M ≤ L → ContinuousDensity (G.μ M)
  (fun (f : (D.schwartz L).Tests) γ => G.orbital L M γ f)

/-- `L¹` continuity of the spectral densities, including the discrete index. -/
def SpectralBounds : Prop := ∀ L M, M ≤ L → ContinuousDensity (P.μ M)
  (fun (f : (D.schwartz L).Tests) τ => P.index M τ * P.character L M f τ)

theorem integrable (hG : D.GeometricBounds G) : G.Integrable :=
  G.integrable_of_orbital fun L M h f => (hG L M h).integrable f

theorem continuous_geometric (hG : D.GeometricBounds G) (L : S.Levi) :
    Continuous (fun f : (D.schwartz L).Tests => G.side L f) := by
  unfold Geometric.side
  apply continuous_finsetSum
  intro M _
  by_cases h : M ≤ L
  · simp only [ite_eq_left h]
    exact continuous_const.mul (hG L M h).continuous_integral
  · simp only [ite_eq_right h]; exact continuous_const

theorem continuous_spectral (hP : D.SpectralBounds P) (L : S.Levi) :
    Continuous (fun f : (D.schwartz L).Tests => P.side L f) := by
  unfold Spectral.side
  apply continuous_finsetSum
  intro M _
  by_cases h : M ≤ L
  · simp only [ite_eq_left h]
    exact continuous_const.mul (hP L M h).continuous_integral
  · simp only [ite_eq_right h]; exact continuous_const

/-- The geometric expansion extends from the dense test space. -/
theorem geometricExpansion (hc : ∀ L, Continuous (D.J L)) (hG : D.GeometricBounds G)
    (hg : ∀ L f, D.J L (D.embed L f) = G.side L (D.embed L f)) : G.Expansion :=
  fun L => congrFun (D.extend L (hc L) (D.continuous_geometric G hG L) (hg L))

/-- The spectral expansion extends with the same `J`. -/
theorem spectralExpansion (hc : ∀ L, Continuous (D.J L)) (hP : D.SpectralBounds P)
    (hp : ∀ L f, D.J L (D.embed L f) = P.side L (D.embed L f)) : P.Expansion :=
  fun L => congrFun (D.extend L (hc L) (D.continuous_spectral P hP L) (hp L))

/-- Extension of the canonical normalization. Only the invariant images of the chosen
lifts need to depend continuously on the test. -/
theorem canonical
    (htr : ∀ M τ, Continuous (fun f : (D.schwartz M).Tests => P.trace M f τ))
    (hch : ∀ L M, M ≤ L → ∀ τ, Continuous (fun f : (D.schwartz L).Tests => P.character L M f τ))
    (hl : ∀ L M (h : M < L) τ, Continuous (fun f => P.trace M (D.lift L M h f) τ))
    (ht : ∀ M f τ, P.character M M (D.embed M f) τ = P.trace M (D.embed M f) τ)
    (hw : ∀ L M (h : M < L) f τ, P.trace M (D.lift L M h (D.embed L f)) τ =
      P.character L M (D.embed L f) τ) : P.Canonical := by
  constructor
  · intro M f τ
    exact congrFun (D.extend M (hch M M le_rfl τ) (htr M τ) (fun g => ht M g τ)) f
  · intro L M h f τ
    exact congrFun (D.extend L (hl L M h τ) (hch L M h.le τ) (fun g => hw L M h g τ)) f

/-- Integrability on the discrete spectrum, including the index. -/
theorem integrable_discrete (hP : D.SpectralBounds P) (hC : P.Canonical)
    (L : S.Levi) (f : (D.schwartz L).Tests) :
    Integrable (fun τ => P.index L τ * P.trace L f τ) (P.μ L) := by
  exact ((hP L L le_rfl).integrable f).congr (Filter.Eventually.of_forall fun τ =>
    congrArg (P.index L τ * ·) (hC.1 L f τ))

/-- Both invariant formulas on the full Schwartz models follow from the two Hecke
expansions under `L¹` continuity, continuity of `J`, and canonical normalization. -/
theorem invariant_expansions (hc : ∀ L, Continuous (D.J L)) (hG : D.GeometricBounds G)
    (hP : D.SpectralBounds P) (hC : P.Canonical)
    (hg : ∀ L f, D.J L (D.embed L f) = G.side L (D.embed L f))
    (hp : ∀ L f, D.J L (D.embed L f) = P.side L (D.embed L f))
    (L : S.Levi) (f : (D.schwartz L).Tests) :
    D.tests.invariant L f = G.invariantSide L f ∧ D.tests.invariant L f = P.discrete L f :=
  ⟨G.invariant_eq_invariantSide (D.geometricExpansion G hc hG hg) (D.integrable G hG) L f,
    P.invariant_eq_discrete (D.spectralExpansion P hc hP hp) hC L f⟩

end SchwartzData
end Langlands.TraceFormula.Ordinary.LocalTrace
