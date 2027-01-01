import Batteries.Tactic.OpenPrivate
import Langlands.Stabilization.TwistedElliptic.DomainConvolution
import Langlands.Global.LeftCosetWeilMeasure
import Langlands.Global.AdelicRelativeSpectralTransformRescale
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.TraceClassIdealProof

/-! # Transferring trace class from a left quotient to a fundamental domain -/

noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace Langlands.Analysis

open Global Global.LeftCosetSpace OperatorIdeals
open private domain_selector domain_unfold from Langlands.Stabilization.TwistedElliptic.DomainConvolution

universe u

section Pullback

variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {Γ : Subgroup G} [Countable Γ] {m : Measure G} [m.IsMulLeftInvariant]
  {D : Set G}

/-- Pullback along the projection, and transport in the opposite direction
along a measurable choice of representatives, with a change of scale. -/
private theorem domain_maps (hD : IsFundamentalDomain Γ D m)
    (ν : Measure (LeftCosetSpace Γ)) {c : ℝ≥0} (hc : c ≠ 0)
    (he : quotientMeasure Γ m D = c • ν) :
    let dm := m.restrict D
    ∃ (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 dm) (C : Lp ℂ 2 dm →L[ℂ] Lp ℂ 2 ν),
      (∀ ψ, (B ψ : G → ℂ) =ᵐ[dm] fun x => ψ (mk Γ x)) ∧
      (∀ φ, (fun x => C φ (mk Γ x)) =ᵐ[dm] (φ : G → ℂ)) := by
  let ρ := quotientMeasure Γ m D
  have he' : ν = (↑c⁻¹ : ℝ≥0∞) • ρ := by
    change ν = (c⁻¹ : ℝ≥0) • quotientMeasure Γ m D
    rw [he, inv_smul_smul₀ hc]
  have he₀ : ρ = (c : ℝ≥0∞) • ν := he
  obtain ⟨s, hm, hi, hs, -⟩ := domain_selector hD
  let r := lift Γ s hi
  have hr : Measurable r := measurable_from_quotient.mpr hm
  have hp : MeasurePreserving r ρ (m.restrict D) := by
    refine ⟨hr, ?_⟩
    rw [show ρ = Measure.map (mk Γ) (m.restrict D) from rfl,
      Measure.map_map hr (measurable_mk Γ), Measure.map_congr (show r ∘ mk Γ =ᵐ[m.restrict D] id from hs),
      Measure.map_id]
  have hq := measurePreserving_mk Γ m D
  let U : Lp ℂ 2 ρ →ₗᵢ[ℂ] Lp ℂ 2 (m.restrict D) := Lp.compMeasurePreservingₗᵢ ℂ _ hq
  let V : Lp ℂ 2 (m.restrict D) →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ _ hp
  refine ⟨U.toContinuousLinearMap.comp (lpRescale ENNReal.coe_ne_top he₀),
    (lpRescale ENNReal.coe_ne_top he').comp V.toContinuousLinearMap, fun ψ => ?_, fun φ => ?_⟩
  · exact (Lp.coeFn_compMeasurePreserving _ hq).trans
      (hq.quasiMeasurePreserving.ae (coeFn_lpRescale ENNReal.coe_ne_top he₀ ψ))
  · have hφ : ⇑(lpRescale ENNReal.coe_ne_top he' (V φ)) =ᵐ[ρ] ⇑(V φ) :=
      (coeFn_lpRescale ENNReal.coe_ne_top he' (V φ)).filter_mono (ae_le_of_eq_smul he₀)
    refine EventuallyEq.trans (hq.quasiMeasurePreserving.ae (hφ.trans (Lp.coeFn_compMeasurePreserving φ hp))) ?_
    filter_upwards [hs] with x hx
    exact congrArg φ hx

private theorem unfold_quotient (hD : IsFundamentalDomain Γ D m)
    (ψ : LeftCosetSpace Γ → ℂ) (f : G → ℂ) (x : G)
    (hf : Integrable (fun g => f g * ψ (mk Γ (x * g))) m) :
    (∫ g, f g * ψ (mk Γ (x * g)) ∂m) =
      ∫ y in D, (∑' γ : Γ, f (x⁻¹ * γ.val * y)) * ψ (mk Γ y) ∂m := by
  obtain ⟨s, -, hi, hs, horb⟩ := domain_selector hD
  have he : (fun g => f g * ψ (mk Γ (x * g))) =ᵐ[m]
      fun g => f g * ψ (mk Γ (s (x * g))) := by
    filter_upwards [(measurePreserving_mul_left m x).quasiMeasurePreserving.ae horb] with g hg
    obtain ⟨γ, hγ⟩ := hg
    rw [hγ, mk_subgroup_mul]
  exact (integral_congr_ae he).trans (domain_unfold hD s hi hs (ψ ∘ mk Γ) f x (hf.congr he))

end Pullback

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  {Γ : Subgroup G} [BorelSpace (LeftCosetSpace Γ)]

/-- The quotient pushforward of the domain measure differs from a compatible
quotient measure by the ratio of two Haar normalization factors. -/
private theorem domain_scale (hΓ : IsDiscrete (Γ : Set G)) {μ m : Measure G}
    [μ.IsHaarMeasure] [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {D : Set G} (hD : IsFundamentalDomain Γ D m)
    {δ : Measure Γ} [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
    {ν : Measure (LeftCosetSpace Γ)} (hν : QuotientIntegration.IsCompatible Γ μ δ ν) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ quotientMeasure Γ m D = c • ν := by
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp hΓ
  let := isFiniteMeasureOnCompacts_count Γ hΓ
  let : (Measure.count : Measure Γ).IsOpenPosMeasure := ⟨fun _ _ h => Measure.count_ne_zero h⟩
  obtain ⟨b, hb, hδ⟩ := QuotientIntegration.exists_eq_smul_of_isMulRightInvariant δ Measure.count
  let a := Measure.haarScalarFactor m μ
  have ha : a ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure m μ).ne'
  have hm : m = a • μ := Measure.isMulLeftInvariant_eq_smul m μ
  have hh := QuotientIntegration.IsCompatible.smul_eq_smul (Γ.isClosed_of_isDiscrete hΓ)
    hν (discreteQuotientMeasure_isCompatible Γ hΓ m (NeZero.ne _)) hm hδ
  rw [discreteQuotientMeasure_eq Γ hΓ m hD] at hh
  refine ⟨b⁻¹ * a, mul_ne_zero (inv_ne_zero hb) ha, ?_⟩
  rw [mul_smul, ← hh, inv_smul_smul₀ hb]

/-- A trace-class quotient convolution, in pointwise form, gives trace class
for any bounded realization of the periodized kernel on a fundamental domain. -/
theorem traceClass_domain_of_quotient (hΓ : IsDiscrete (Γ : Set G)) {μ m : Measure G}
    [μ.IsHaarMeasure] [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {D : Set G} (hD : IsFundamentalDomain Γ D m)
    {δ : Measure Γ} [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
    {ν : Measure (LeftCosetSpace Γ)} (hν : QuotientIntegration.IsCompatible Γ μ δ ν)
    (f : G → ℂ) (R : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hR : IsTraceClass R)
    (hr : ∀ ψ : Lp ℂ 2 ν,
      (∀ᵐ q ∂ν, Integrable (fun g => f g * ψ (rightTranslate Γ g q)) μ) ∧
      (R ψ : LeftCosetSpace Γ → ℂ) =ᵐ[ν] fun q => ∫ g, f g * ψ (rightTranslate Γ g q) ∂μ) :
    let dm := m.restrict D
    ∀ T : Lp ℂ 2 dm →L[ℂ] Lp ℂ 2 dm,
      (∀ φ, (T φ : G → ℂ) =ᵐ[dm] fun x =>
        ∫ y, (∑' γ : Γ, f (x⁻¹ * γ.val * y)) * φ y ∂dm) → IsTraceClass T := by
  intro dm T hT
  let := countable_of_isDiscrete Γ hΓ
  obtain ⟨c, hc, he⟩ := domain_scale hΓ hD hν
  obtain ⟨B, C, hB, hC⟩ := domain_maps hD ν hc he
  let a := Measure.haarScalarFactor m μ
  have hm : m = a • μ := Measure.isMulLeftInvariant_eq_smul m μ
  suffices T = (a : ℂ) • (B.comp R).comp C by
    rw [this]
    exact isTraceClass_smul _ _ (isTraceClass_sandwich R B C hR)
  refine ContinuousLinearMap.ext fun φ => Lp.ext ((hT φ).trans ?_)
  let ψ := C φ
  have hq := (measurePreserving_mk Γ m D).quasiMeasurePreserving
  have hl : ae (quotientMeasure Γ m D) ≤ ae ν := ae_le_of_eq_smul (c := (c : ℝ≥0∞)) he
  obtain ⟨hi, hp⟩ := hr ψ
  change _ =ᵐ[dm] ⇑((a : ℂ) • B (R ψ))
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul (a : ℂ) (B (R ψ))).symm
  filter_upwards [hB (R ψ), hq.ae (hi.filter_mono hl), hq.ae (hp.filter_mono hl)] with x hx hix hpx
  change _ = (a : ℂ) • (B (R ψ)) x
  rw [hx, hpx]
  have him : Integrable (fun g => f g * ψ (mk Γ (x * g))) m := by
    rw [hm]
    exact hix.smul_measure_nnreal
  refine Eq.trans (b := ∫ y in D, (∑' γ : Γ, f (x⁻¹ * γ.val * y)) * ψ (mk Γ y) ∂m) ?_ ?_
  · exact integral_congr_ae ((hC φ).symm.mono fun _ hy => congrArg (_ * ·) hy)
  rw [← unfold_quotient hD ψ f x him, hm, integral_smul_nnreal_measure]
  simp only [rightTranslate_mk, NNReal.smul_def, Complex.real_smul, smul_eq_mul]

end Langlands.Analysis
