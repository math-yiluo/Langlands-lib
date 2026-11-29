import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrated isometric actions and product Haar measure -/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula.RestrictedTensor

universe uG uD uE uH

section Integration

variable {G : Type uG} [Group G] [MeasurableSpace G]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (μ : Measure G) (π : G →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)

open Classical in
/-- The integrated action extended by zero to weights outside `L¹`. -/
def integrate (f : G → ℂ) : E →L[ℂ] E :=
  if hf : Integrable f μ then Analysis.integratedIsometricAction μ π hn hm f hf else 0

theorem integrate_eq (f : G → ℂ) (hf : Integrable f μ) :
    integrate μ π hn hm f = Analysis.integratedIsometricAction μ π hn hm f hf := by
  simp only [integrate, hf, ↓reduceDIte]

theorem integrate_of_not_integrable (f : G → ℂ) (hf : ¬ Integrable f μ) :
    integrate μ π hn hm f = 0 := by simp only [integrate, hf, ↓reduceDIte]

theorem integrate_eq_zero_of_ae_eq_zero {f : G → ℂ} (hf : f =ᵐ[μ] 0) :
    integrate μ π hn hm f = 0 := by
  have h0 : Integrable (0 : G → ℂ) μ := by simp
  rw [integrate_eq μ π hn hm f (h0.congr hf.symm)]
  ext1 x
  rw [Analysis.integratedIsometricAction_apply, zero_apply]
  calc
    (∫ g, f g • π g x ∂μ) = ∫ _ : G, (0 : E) ∂μ :=
      integral_congr_ae (hf.mono fun g h => by simp [show f g = 0 from h])
    _ = 0 := integral_zero _ _

/-- A bounded operator intertwining two norm-preserving actions intertwines their integrated
operators, for every weight. -/
theorem integrate_intertwine
    {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (σ : G →* (H →L[ℂ] H)) (hs : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hsm : ∀ x, AEStronglyMeasurable (fun g => σ g x) μ)
    (D : H →L[ℂ] E) (hD : ∀ g x, D (σ g x) = π g (D x)) (f : G → ℂ) (x : H) :
    integrate μ π hn hm f (D x) = D (integrate μ σ hs hsm f x) := by
  by_cases hf : Integrable f μ
  · simp only [integrate_eq _ _ _ _ _ hf, Analysis.integratedIsometricAction_apply]
    rw [← D.integral_comp_comm (Analysis.isometricActionIntegrand_integrable μ σ hs hsm f hf x)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    change f g • π g (D x) = D (f g • σ g x)
    rw [map_smul, hD]
  · simp only [integrate_of_not_integrable _ _ _ _ _ hf, zero_apply, map_zero]

/-- Commutation with every group operator implies commutation with any integrated weight. -/
theorem commute_integrate (Y : E →L[ℂ] E) (hY : ∀ g, Commute Y (π g)) (f : G → ℂ) :
    Commute Y (integrate μ π hn hm f) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (integrate_intertwine μ π hn hm π hn hm Y
    (fun g x => congrArg (fun T : E →L[ℂ] E => T x) (hY g).eq) f x).symm

/-- The integral is independent of which proofs are used for equal actions. -/
theorem integrate_congr_action (τ : G →* (E →L[ℂ] E)) (h : π = τ)
    (htn : ∀ g x, ‖τ g x‖ = ‖x‖)
    (htm : ∀ x, AEStronglyMeasurable (fun g => τ g x) μ) (f : G → ℂ) :
    integrate μ π hn hm f = integrate μ τ htn htm f := by
  subst τ
  rfl

end Integration

section Product

variable {G : Type uG} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {D : Type uD} [Group D] [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SecondCountableTopology G] [SecondCountableTopology D]
  (μ : Measure G) [SigmaFinite μ] (ν : Measure D) [SigmaFinite ν]
  (π : G × D →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hc : ∀ x, Continuous (fun p => π p x))

local notation "σ" => π.comp (MonoidHom.inl G D)
local notation "τ" => π.comp (MonoidHom.inr G D)

/-- For σ-finite measures on second countable groups and an action of the product with
continuous orbit maps, the operator of a product weight is the composition of the operators of
the factors. This includes the cases where a weight fails to be integrable. -/
theorem integrate_prod (f : G → ℂ) (b : D → ℂ) :
    integrate (μ.prod ν) π hn (fun x => (hc x).aestronglyMeasurable)
      (fun p => f p.1 * b p.2) =
    integrate μ σ (fun g => hn (g, 1))
        (fun x => ((hc x).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) f *
      integrate ν τ (fun d => hn (1, d))
        (fun x => ((hc x).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) b := by
  by_cases hb : Integrable b ν
  · by_cases hf : Integrable f μ
    · have hfb := hf.mul_prod hb
      simp only [integrate, hf, hb, hfb, ↓reduceDIte]
      ext1 x
      change (∫ p, (f p.1 * b p.2) • π p x ∂(μ.prod ν)) =
        ∫ g, f g • π (g, 1) (∫ d, b d • π (1, d) x ∂ν) ∂μ
      rw [integral_prod _ (Analysis.isometricActionIntegrand_integrable (μ.prod ν) π hn
        (fun x => (hc x).aestronglyMeasurable) _ hfb x)]
      congr 1
      funext g
      have hd : Integrable (fun d => b d • τ d x) ν :=
        Analysis.isometricActionIntegrand_integrable ν τ (fun d => hn (1, d))
          (fun x => ((hc x).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) b hb x
      change (∫ d, (f g * b d) • π (g, d) x ∂ν) =
        f g • π (g, 1) (∫ d, b d • π (1, d) x ∂ν)
      change Integrable (fun d => b d • π (1, d) x) ν at hd
      rw [← (π (g, 1)).integral_comp_comm hd, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with d
      change (f g * b d) • π (g, d) x = f g • π (g, 1) (b d • π (1, d) x)
      rw [map_smul, ← mul_smul]
      congr 1
      have hgd : (g, d) = (g, 1) * (1, d) := by simp
      exact congrArg (fun T : E →L[ℂ] E => T x) ((congrArg π hgd).trans (map_mul π _ _))
    · have hzero : integrate μ σ (fun g => hn (g, 1))
          (fun x => ((hc x).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) f = 0 := by
        simp only [integrate, hf, ↓reduceDIte]
      rw [hzero, zero_mul]
      by_cases h : Integrable (fun p : G × D => f p.1 * b p.2) (μ.prod ν)
      · have hb0 : b =ᵐ[ν] 0 := h.prod_left_ae.mono fun d hd => by
          by_contra! hd0
          apply hf
          have h' := hd.const_mul (b d)⁻¹
          simp only at h'
          simpa only [mul_left_comm ((b d)⁻¹), inv_mul_cancel₀ hd0, mul_one] using h'
        exact integrate_eq_zero_of_ae_eq_zero _ _ _ _
          (((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp hb0).mono fun p hp => by
            change b p.2 = 0 at hp
            simp [hp])
      · exact integrate_of_not_integrable _ _ _ _ _ h
  · have hzero : integrate ν τ (fun d => hn (1, d))
        (fun x => ((hc x).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) b = 0 := by
      simp only [integrate, hb, ↓reduceDIte]
    rw [hzero, mul_zero]
    by_cases h : Integrable (fun p : G × D => f p.1 * b p.2) (μ.prod ν)
    · have hf0 : f =ᵐ[μ] 0 := h.prod_right_ae.mono fun g hg => by
        by_contra! hg0
        apply hb
        simpa only [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] using hg.const_mul (f g)⁻¹
      exact integrate_eq_zero_of_ae_eq_zero _ _ _ _
        (((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp hf0).mono fun p hp => by
          change f p.1 = 0 at hp
          simp [hp])
    · exact integrate_of_not_integrable _ _ _ _ _ h

/-- Equivariant change of variables along a measure-preserving topological group equivalence. -/
theorem integrate_equiv (e : D ≃ₜ* G) (η : Measure D) (μ : Measure G)
    (he : Measure.map e η = μ) (R : G →* (E →L[ℂ] E))
    (hRn : ∀ g x, ‖R g x‖ = ‖x‖) (hRc : ∀ x, Continuous (fun g => R g x))
    (f : G → ℂ) :
    integrate μ R hRn (fun x => (hRc x).aestronglyMeasurable) f =
      integrate η (R.comp e.toMonoidHom) (fun d => hRn (e d))
        (fun x => ((hRc x).comp e.continuous).aestronglyMeasurable) (f ∘ e) := by
  let em := e.toHomeomorph.toMeasurableEquiv
  have hchange : Integrable f μ ↔ Integrable (f ∘ e) η := by
    rw [← he]
    exact integrable_map_equiv em f
  by_cases hf : Integrable f μ
  · simp only [integrate, hf, hchange.mp hf, ↓reduceDIte]
    ext1 x
    change (∫ g, f g • R g x ∂μ) = ∫ d, f (e d) • R (e d) x ∂η
    rw [← he]
    exact integral_map_equiv em _
  · have hf' : ¬ Integrable (f ∘ e) η := fun hf' => hf (hchange.mpr hf')
    simp only [integrate, hf, hf', ↓reduceDIte]

end Product

section Haar

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {D : Type uD} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]

/-- For a topological group isomorphism `e : G × D ≃ A` with `G`, `D` locally compact and second
countable, and Haar measures `μ` on `G` and `ν` on `A`, there is a Haar measure `η` on `D` such
that `ν` is the image of `μ.prod η`. -/
theorem exists_productHaar (e : G × D ≃ₜ* A) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure A) [ν.IsHaarMeasure] :
    ∃ η : Measure D, η.IsHaarMeasure ∧ Measure.map e (μ.prod η) = ν := by
  let pull := Measure.map e.symm ν
  let η₀ : Measure D := Measure.haar
  let c := Measure.haarScalarFactor pull (μ.prod η₀)
  have h : pull = c • (μ.prod η₀) := Measure.isMulLeftInvariant_eq_smul pull (μ.prod η₀)
  have hc : c ≠ 0 := by
    intro hz
    exact (NeZero.ne pull) (by simpa only [hz, zero_smul] using h)
  refine ⟨c • η₀, Measure.IsHaarMeasure.nnreal_smul η₀ hc, ?_⟩
  rw [Measure.prod_smul_right, ← h]
  exact MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv

end Haar

end Langlands.TraceFormula.RestrictedTensor
