import Langlands.TraceFormula.CyclicInductionAuxiliaryGlobalTest
import Langlands.TraceFormula.LocalDeterminantUnitSelectorOfCompletion

/-!
# A Galois-invariant selector at the distinguished completion

The Galois average of the determinant-unit selector gives the distinguished
test for the ordinary trace formula in completion coordinates.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.Global Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uK uV uW

/-- In the coordinates of the cyclic local extension, the distinguished selector
is Galois invariant and transfer compatible. At the finite completion it has a
nonempty open orbital nonvanishing window. A nonzero trace there detects a
Galois conjugate of the representation in the unitary unramified twist class
of the prescribed square-integrable reference. -/
def CyclicInductionDistinguishedSelectionTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (d r : ℕ), IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    ∀ (K : Type uK) [Field K] [NumberField K] (w : FinitePlace K)
      (θ : E ≃+* w.adicCompletion K) (hθ : Continuous θ) (hθ' : Continuous θ.symm),
    haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
    letI : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
    haveI : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
    letI : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
    haveI : IsNonarchimedeanLocalField (w.adicCompletion K) :=
      (CompletionPadic.topologicalData w).localField
    haveI := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
    letI : MeasurableSpace (FiniteLocalGL K (r + 1) w) := borel _
    haveI : BorelSpace (FiniteLocalGL K (r + 1) w) := ⟨rfl⟩
    ∀ (μ : Measure (FiniteLocalGL K (r + 1) w)) [μ.IsHaarMeasure]
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) V) (hτ : IsAdmissible τ),
      τ.IsIrreducible → IsSquareIntegrable τ →
    let e := generalLinearRingEquiv (n := r + 1) θ hθ hθ'
    haveI := e.symm.isHaarMeasure_map μ
    ∃ Φ : SchwartzBruhat (GeneralLinear (r + 1) E),
      let f := Hecke.TestFunction.pullback e.symm.toHomeomorph Φ
      (∀ (s : E ≃ₐ[F] E) g, Φ (entrywiseAut s (r + 1) g) = Φ g) ∧
      IsKappaTransferCompatible b κ σ e₀ (μ.map e.symm) ⇑Φ ∧
      Character.distribution (μ.map e.symm) τ hτ Φ ≠ 0 ∧
      HasOrdinaryOrbitalNonvanishingWindow (L := K) (w := w) f ∧
      ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (FiniteLocalGL K (r + 1) w) W) (hπ : IsAdmissible π),
        IsUnitarizable π → (∃ ψ : UnitaryAdditiveCharacter (w.adicCompletion K),
          Whittaker.IsGeneric ψ r π) →
        Character.distribution μ π hπ f ≠ 0 →
        ∃ s : E ≃ₐ[F] E, IsUnitaryUnramifiedDeterminantTwist
          ((π.comp e.toMonoidHom).comp
            (TwistedVanDijk.entrywiseContinuousAut s (r + 1)).symm.toMonoidHom) τ

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Construct the determinant-unit test in the prescribed field and average
over the local Galois group. Transport the orbital window and the character
distribution to the completion using the entrywise equivalence. -/
theorem cyclicInductionDistinguishedSelectionTest :
    CyclicInductionDistinguishedSelectionTestStatement.{u, v, uK, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d r hσ κ hκ b e₀ he₀ hfix K _ _ w θ hθ hθ'
  let := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  let : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  let : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  let : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  let : ValuativeRel (w.adicCompletion K) := (CompletionPadic.topologicalData w).valuativeRel
  have : IsNonarchimedeanLocalField (w.adicCompletion K) := (CompletionPadic.topologicalData w).localField
  let := LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) (r + 1)
  let : MeasurableSpace (FiniteLocalGL K (r + 1) w) := borel _
  let : BorelSpace (FiniteLocalGL K (r + 1) w) := ⟨rfl⟩
  intro μ _ V _ _ τ hτ hi hs e
  let := e.symm.isHaarMeasure_map μ
  obtain ⟨hu, hgen, φ, hsupp, hell, hne, hselV, hselW⟩ :=
    localDeterminantUnitSelectorOfCompletion.{uK, v, uV, uW} K w r E θ hθ hθ'
      (μ.map e.symm) V τ hτ hi hs
  obtain ⟨Φ, hinv, _, _, hcompat, htrace, hsel, U, hUo, hUne, hU⟩ :=
    cyclicInductionGaloisSelectionTest.{u, v, uV, uW} F E σ d r hσ κ hκ b e₀ he₀ hfix
      (μ.map e.symm) V τ hτ hu hgen φ hsupp hell hne hselV hselW
  refine ⟨Φ, hinv, hcompat, htrace, ?_, ?_⟩
  · refine ⟨e.symm ⁻¹' U, hUo.preimage e.symm.continuous, ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := hUne
      exact ⟨e γ, by simpa only [Set.mem_preimage, e.symm_apply_apply] using hγ⟩
    · intro γ hγ μ' _ μγ _ _ νγ hc
      let eT := WeightedOrbitalEquiv.centralizerEquiv e.symm γ
      let eQ := WeightedOrbitalEquiv.quotientEquiv e.symm γ
      have := e.symm.isHaarMeasure_map μ'
      have := eT.isHaarMeasure_map μγ
      have := isMulRightInvariant_map eT μγ
      have hc' := isCompatible_map_equiv e.symm _ _ eT (fun _ => rfl) eQ (fun _ => rfl) μ' μγ νγ hc
      change orbitalIntegral γ νγ (⇑Φ ∘ e.symm) ≠ 0
      rw [← orbitalIntegral_map_quotientEquiv e.symm γ νγ Φ]
      exact (hU (e.symm γ) hγ).2.2 (μ'.map e.symm) (μγ.map eT) (νγ.map eQ) hc'
  · intro W _ _ π hπ hπu hπgen hπne
    let π' := π.comp e.toMonoidHom
    have hπ' := isAdmissible_comp_continuousMulEquiv π e hπ
    have htr := distribution_comp_equiv e (μ.map e.symm) π hπ hπ' Φ
    have htr' : Character.distribution (μ.map e.symm) π' hπ' Φ =
        Character.distribution μ π hπ (Hecke.TestFunction.pullback e.symm.toHomeomorph Φ) := by
      have hμ (μ₀ : Measure (FiniteLocalGL K (r + 1) w)) [μ₀.IsHaarMeasure] (heq : μ₀ = μ) :
          Character.distribution μ₀ π hπ = Character.distribution μ π hπ := by
        subst μ₀
        rfl
      have := e.isHaarMeasure_map (μ.map e.symm)
      rw [hμ _ (map_symm_map e μ)] at htr
      exact htr
    obtain ⟨ψ, hψ⟩ := hπgen
    have hgen' := isGeneric_of_ringEquiv θ hθ hθ' π π' (fun _ => rfl) ψ hψ
    exact hsel W π' hπ' (hπu.comp e.toMonoidHom) ⟨_, hgen'⟩ (htr'.symm ▸ hπne)

end Langlands.TraceFormula
