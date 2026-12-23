import Langlands.TraceFormula.Ordinary.SpectralCoefficient

/-! # Regrouping the integrals on the inducing orbits -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical ENNReal

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

universe w

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {M N : S.Levi}

/-- Regrouping by the local label, before taking any sums. -/
def GlobalLabels.orbitEquiv (C : GlobalLabels.{w} P t) (M : S.Levi) :
    (Σ ρ : P.disc M, C.Fibre ρ) ≃ C.Spherical M :=
  (Equiv.sigmaCongrLeft (β := (C.labels M).Fibre) (C.classes M)).trans
    (Equiv.sigmaFiberEquiv (C.labels M).loc)

theorem GlobalLabels.orbitEquiv_apply (C : GlobalLabels.{w} P t) (M : S.Levi)
    (p : Σ ρ : P.disc M, C.Fibre ρ) : C.orbitEquiv M p = p.2.val := rfl

def GlobalLabels.inside (C : GlobalLabels.{w} P t) (M : S.Levi) (σ : C.Spherical M) : P.disc M :=
  (C.classes M).symm ((C.labels M).loc σ)

@[simp] theorem GlobalLabels.inside_orbitEquiv (C : GlobalLabels.{w} P t) (M : S.Levi)
    (p : Σ ρ : P.disc M, C.Fibre ρ) : C.inside M (C.orbitEquiv M p) = p.1 := by
  have he : (C.labels M).loc p.2.val = C.classes M p.1 := p.2.property
  rw [inside, orbitEquiv_apply, he, Equiv.symm_apply_apply]

private theorem norm_integral_sum_bound {X I : Type*} [MeasurableSpace X] [Countable I]
    {m : Measure X} {u : I → X → ℂ} (hu : ∀ i, Integrable (u i) m)
    (hs : Summable fun i => ∫ x, ‖u i x‖ ∂m) :
    (∫ x, ‖∑' i, u i x‖ ∂m) ≤ ∑' i, ∫ x, ‖u i x‖ ∂m := by
  have hp (i : I) : 0 ≤ ∫ x, ‖u i x‖ ∂m := integral_nonneg fun _ => norm_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm
    (KernelDiagonal.integrable_tsum_of_summable_integral_norm hu hs),
    ENNReal.ofReal_tsum_of_nonneg hp hs]
  calc
    _ ≤ ∫⁻ x, ∑' i, ‖u i x‖ₑ ∂m := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖u i x‖ₑ ∂m := lintegral_tsum fun i => (hu i).aestronglyMeasurable.enorm
    _ = _ := tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (hu i)).symm

namespace OutsideData

attribute [local instance] normed inner finite measurable borel

variable (D : OutsideData C)

/-- The test evaluated on the chosen branch and multiplied by a single
outside term, with the local class retained as part of the index. -/
def orbitTerm (h : M ≤ N) (f : L.Rep N → ℂ) (p : Σ ρ : P.disc M, C.Fibre ρ)
    (ξ : L.RelativeTwists h) : ℂ := D.term h p.2.val ξ * f (P.branch h p.1 ξ)

/-- Hypotheses for one test, separating generic restriction, rapid decay,
and the absolute estimate on the original global series. -/
structure OrbitEstimate (N : S.Levi) (f : L.Rep N → ℂ) : Prop where
  measurable : StronglyMeasurable (fun π => spectralCoefficient D N π * f π)
  countable : ∀ M : S.Levi, M ≤ N → Countable (C.Spherical M)
  regular : ∀ (M : S.Levi) (h : M ≤ N) (ρ : P.disc M),
    ∀ᵐ ξ ∂P.axis h, D.Regular h ρ ξ (P.branch h ρ ξ)
  test : ∀ (M : S.Levi) (h : M ≤ N) (ρ : P.disc M), StronglyMeasurable (f ∘ P.branch h ρ)
  rapid : ∀ (M : S.Levi) (h : M ≤ N) (ρ : P.disc M) (n : ℕ), ∃ K : ℝ,
    ∀ ξ, ‖f (P.branch h ρ ξ)‖ * (1 + ‖D.parameter h ξ‖) ^ n ≤ K
  absolute : ∀ (M : S.Levi) (h : M ≤ N), Summable (fun p => ∫ ξ, ‖D.orbitTerm h f p ξ‖ ∂P.axis h)

namespace OrbitEstimate

variable {D} {f : L.Rep N → ℂ} (H : D.OrbitEstimate N f)

include H in
theorem term_integrable (h : M ≤ N) (p : Σ ρ : P.disc M, C.Fibre ρ) :
    Integrable (D.orbitTerm h f p) (P.axis h) :=
  D.integrable_term h p.2.val (f ∘ P.branch h p.1) (H.test M h p.1) (H.rapid M h p.1)

include H in
theorem orbit_ae (h : M ≤ N) (ρ : P.disc M) :
    P.inducedValue h (fun π => spectralCoefficient D N π * f π) ρ =ᵐ[P.axis h]
      (fun ξ => ∑' σ : C.Fibre ρ, D.orbitTerm h f ⟨ρ, σ⟩ ξ) := by
  refine (P.inducedValue_ae h _ ρ).trans ?_
  filter_upwards [H.regular M h ρ] with ξ hξ
  simp only [Function.comp_apply, D.coefficient_regular hξ, weight, orbitTerm, tsum_mul_right]

include H in
theorem fibre (h : M ≤ N) (ρ : P.disc M) :
    Integrable (P.inducedValue h (fun π => spectralCoefficient D N π * f π) ρ) (P.axis h) ∧
    HasSum (fun σ : C.Fibre ρ => ∫ ξ, D.orbitTerm h f ⟨ρ, σ⟩ ξ ∂P.axis h)
      (∫ ξ, P.inducedValue h (fun π => spectralCoefficient D N π * f π) ρ ξ ∂P.axis h) := by
  have := H.countable M h
  have hi (σ : C.Fibre ρ) := H.term_integrable h ⟨ρ, σ⟩
  have hs := (H.absolute M h).sigma_factor ρ
  rw [integrable_congr (H.orbit_ae h ρ), integral_congr_ae (H.orbit_ae h ρ)]
  exact ⟨KernelDiagonal.integrable_tsum_of_summable_integral_norm hi hs,
    hasSum_integral_of_summable_integral_norm hi hs⟩

include H in
theorem integrable : Integrable (fun π => spectralCoefficient D N π * f π) (P.spectralMeasure N) := by
  apply P.integrable_iff.mpr
  intro M h
  have := H.countable M h
  apply (P.integrable_induced_iff h H.measurable).mpr
  refine ⟨fun ρ => (H.fibre h ρ).1, ?_⟩
  apply (H.absolute M h).sigma.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro ρ
  have he := H.orbit_ae h ρ
  have he' := he.mono (fun _ hξ => congrArg norm hξ)
  refine le_trans (le_of_eq (integral_congr_ae he')) ?_
  exact norm_integral_sum_bound (fun σ : C.Fibre ρ => H.term_integrable h ⟨ρ, σ⟩)
    ((H.absolute M h).sigma_factor ρ)

include H in
theorem integral :
    (∫ π, spectralCoefficient D N π * f π ∂P.spectralMeasure N) = ∑ M : S.Levi,
      if h : M ≤ N then S.weight N M * ∑' p, ∫ ξ, D.orbitTerm h f p ξ ∂P.axis h else 0 := by
  rw [P.integral_spectralMeasure H.integrable]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M ≤ N
  · have hs : Summable (fun p => ∫ ξ, D.orbitTerm h f p ξ ∂P.axis h) :=
      (H.absolute M h).of_norm_bounded fun _ => norm_integral_le_integral_norm _
    rw [dite_eq_left h, dite_eq_left h, hs.tsum_sigma]
    exact congrArg (S.weight N M * ·) (tsum_congr fun ρ => (H.fibre h ρ).2.tsum_eq.symm)
  · simp [h]

include H in
theorem integral_spherical :
    (∫ π, spectralCoefficient D N π * f π ∂P.spectralMeasure N) = ∑ M : S.Levi,
      if h : M ≤ N then S.weight N M * ∑' σ : C.Spherical M,
        ∫ ξ, D.term h σ ξ * f (P.branch h (C.inside M σ) ξ) ∂P.axis h else 0 := by
  rw [H.integral]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M ≤ N
  · rw [dite_eq_left h, dite_eq_left h, ← (C.orbitEquiv M).tsum_eq (fun σ =>
      ∫ ξ, D.term h σ ξ * f (P.branch h (C.inside M σ) ξ) ∂P.axis h)]
    simp only [GlobalLabels.inside_orbitEquiv]
    rfl
  · simp [h]

end OrbitEstimate
end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
