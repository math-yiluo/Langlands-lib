import Langlands.BaseChange.CyclicInductionSmoothArchimedeanMatching
import Langlands.TraceFormula.ArchimedeanParabolicHaarData
import Langlands.TraceFormula.ArchimedeanParabolicSquare

/-! # Matched split archimedean tests from convolution squares -/

noncomputable section

open MeasureTheory Topology ComplexConjugate
open scoped NNReal ENNReal CompactlySupported ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.TraceFormula

open Langlands.Archimedean Langlands.BaseChange Langlands.GeneralLinear Langlands.JacquetLanglands

open private splitMatching_of_descentMap from Langlands.BaseChange.CyclicInductionSmoothArchimedeanMatching

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {A : Type w} [RCLike A] {m d : ℕ} (hm : 0 < m)

set_option hygiene false in local notation "N" => m * d
set_option hygiene false in local notation "G" => GeneralLinear (m * d) F
set_option hygiene false in local notation "H" => GeneralLinear m E
set_option hygiene false in local notation "Gₐ" => GeneralLinear (m * d) A
set_option hygiene false in local notation "B" => cyclicInductionSplitBlockShape m d hm
set_option hygiene false in local notation "M" => (B).Levi A
set_option hygiene false in local notation "U" => (B).unipotentRadical A
set_option hygiene false in local notation "K" => unitaryCompact A N
set_option hygiene false in local notation "Q" => K × K

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  [CompactSpace (unitaryCompact A (m * d))]

private local instance archGLMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k A) := borel _
private local instance archGLBorel (k : ℕ) : BorelSpace (GeneralLinear k A) := ⟨rfl⟩
private local instance archGLLC (k : ℕ) : LocallyCompactSpace (GeneralLinear k A) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) A) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → A))
  exact Units.isOpenEmbedding_val.locallyCompactSpace
private local instance archGLSC (k : ℕ) : SecondCountableTopology (GeneralLinear k A) := by
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) A) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → A))
  exact Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable (a : F ≃+* A) (ha : Continuous a) (ha' : Continuous a.symm)
  (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e) (he' : Continuous e.symm)
  (b : Module.Basis (Fin d) F E) (ϖ : G →* Circle) (Δ : H → ℂ)

set_option hygiene false in local notation "eH" => cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he'
set_option hygiene false in local notation "kG" => generalLinearRingEquiv (n := N) a ha ha'

set_option maxHeartbeats 3200000 in
/-- The matched upper factor at a split archimedean place can be chosen as a
positive multiple of a compact average of correlations. The original upper
kernel at the identity compact parameters is nonnegative, detects the identity,
and vanishes outside a prescribed neighborhood. -/
def CyclicInductionSplitSquareTestsStatement : Prop :=
  have := ‹CompactSpace (unitaryCompact A (m * d))›;
  ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
  ∀ (W : Set H), W ∈ 𝓝 (1 : H) →
  ∃ (φ : C_c(G, ℂ)) (f : C_c(H, ℂ)) (β : C_c(Q × H, ℂ)) (κ : Measure K) (s : ℝ),
    κ.IsHaarMeasure ∧ 0 < s ∧
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ϖ Δ μG μH φ f ∧
    ContMDiff (matrixModel A N) 𝓘(ℝ, ℂ) ∞ (fun g => φ ((kG).symm g)) ∧
    ContDiffOn ℝ ∞ (leviExtension B (fun t => f ((eH).symm t))) (leviUnitTuples B) ∧
    (∀ x, f x = (s : ℂ) * ∫ z : Q × H, conj (β z) * β (z.1, z.2 * x) ∂(κ.prod κ).prod μH) ∧
    (∀ x, 0 ≤ (β ((1, 1), x)).re ∧ (β ((1, 1), x)).im = 0) ∧
    0 < (β ((1, 1), (1 : H))).re ∧ (∀ x ∉ W, β ((1, 1), x) = 0)

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Transport the normalized parabolic square through the split Levi coordinates. -/
theorem cyclicInductionSplitSquareTests
    (hHaar : ∀ (μG : Measure Gₐ) [μG.IsHaarMeasure] (μM : Measure M) [μM.IsHaarMeasure],
      ArchimedeanParabolicHaarDataStatement B μG μM)
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d)
    (hShift : ∀ z, e (σ z) = splitCyclicShift F d (e z))
    (e₀ : E) (he₀ : IsUnit e₀) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (aF : F →* ℝ) (haF : ∀ z, aF z = |Algebra.norm ℝ (a z)|)
    (κF : Fˣ →* Circle) (hκF : ∀ z, κF z = 1) (hϖ : ∀ g, ϖ g = 1) :
    CyclicInductionSplitSquareTestsStatement hm a ha ha' e he he' b ϖ
      (algebraInductionTransferFactor aF b κF σ e₀) := by
  intro μG _ μH _ W hW
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_splitLevi hm e b
  let eG := (Langlands.Haar.conjugationContinuousMulEquiv x⁻¹).trans kG
  let ι := algebraRestrictionEmbedding b m
  let μG' := μG.map eG
  let μM := μH.map eH
  let : μG'.IsHaarMeasure := eG.isHaarMeasure_map μG
  let : μM.IsHaarMeasure := (eH).isHaarMeasure_map μH
  have hEmb (γ : H) : eG (ι γ) = (B).leviEmbedding A (eH γ) := by
    change kG (x⁻¹ * ι γ * (x⁻¹)⁻¹) = _
    have hc : x⁻¹ * ι γ * (x⁻¹)⁻¹ =
        (B).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ) := by
      change x⁻¹ * algebraRestrictionEmbedding b m γ * (x⁻¹)⁻¹ = _
      rw [hx γ]
      group
    rw [hc]
    exact Langlands.Jacquet.map_leviEmbedding a.toRingHom B (cyclicInductionSplitLeviEquiv hm e γ)
  have hReg (γ : H) (hγ : IsRegularSemisimple (ι γ)) : IsRegularSemisimple (eG (ι γ)) := by
    change IsRegularSemisimple (kG (x⁻¹ * ι γ * (x⁻¹)⁻¹))
    rw [inv_inv]
    exact (generalLinearRingEquiv_isRegularSemisimple_iff a ha ha' _).mpr
      ((isRegularSemisimple_conj_iff x _).mpr hγ)
  have hΔ (γ : H) (hγ : IsRegularSemisimple (ι γ)) :
      algebraInductionTransferFactor aF b κF σ e₀ γ =
        (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B A (eH γ))| : ℂ) := by
    have hnonneg z : 0 ≤ aF z := by rw [haF]; exact abs_nonneg _
    rw [algebraInductionTransferFactor_splitLevi_of_trivial hm hσ b e hShift e₀ he₀ hEig aF
      hnonneg κF hκF γ hγ, haF]
    have hDisc : a (relativeParabolicDiscriminant B F (cyclicInductionSplitLeviEquiv hm e γ)) =
        relativeParabolicDiscriminant B A (eH γ) :=
      map_relativeParabolicDiscriminant B a.toRingHom (cyclicInductionSplitLeviEquiv hm e γ)
    rw [hDisc]
  let : SecondCountableTopology M := inferInstanceAs
    (SecondCountableTopology (∀ i, GeneralLinear ((B).size i) A))
  let : LocallyCompactSpace M := inferInstanceAs
    (LocallyCompactSpace (∀ i, GeneralLinear ((B).size i) A))
  let : SecondCountableTopology ((B).parabolic A) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace U := (B).unipotentRadicalLocallyCompactSpace A
  obtain ⟨hRight, hInv, ν, κ, c, hν, hκ, hc, hcomp, hDes⟩ := hHaar μG' μM
  let : μG'.IsMulRightInvariant := hRight
  let : μG'.IsInvInvariant := hInv
  let : ν.IsHaarMeasure := hν
  let : κ.IsHaarMeasure := hκ
  obtain ⟨c', hc', T, hT, hTf⟩ := hDes
  let W' : Set M := (eH).symm ⁻¹' W
  have hW' : W' ∈ 𝓝 (1 : M) := by
    have h1 : (eH).symm (1 : M) = (1 : H) := map_one ((eH).symm)
    have hW'' : W ∈ 𝓝 ((eH).symm (1 : M)) := by rwa [h1]
    exact (eH).symm.continuous.continuousAt.preimage_mem_nhds hW''
  obtain ⟨α, hα, hPos, hNZ, hSupp⟩ := exists_smallRadicalKernel B K ν W' hW'
  obtain ⟨ψ, hψ, _, hSM, hSquare⟩ := archimedeanParabolicSquare B K ν μG' μM κ c hc hcomp α hα
  let φ := ψ.comp eG.toHomeomorph.toCocompactMap
  let f := (T ψ).comp (eH).toHomeomorph.toCocompactMap
  let β' := normalizedLeviRadicalKernel B K ν α
  let eP := (Homeomorph.refl Q).prodCongr (eH).toHomeomorph
  let β := β'.comp eP.toCocompactMap
  have hφ' : φ.comp eG.symm.toHomeomorph.toCocompactMap = ψ := by
    ext g
    change ψ (eG (eG.symm g)) = ψ g
    rw [eG.apply_symm_apply]
  have hMatch := splitMatching_of_descentMap ι ϖ _ hϖ eG eH hEmb hReg hΔ μG μH T hT φ
  rw [hφ'] at hMatch
  have hφ : ContMDiff (matrixModel A N) 𝓘(ℝ, ℂ) ∞ (fun g => φ ((kG).symm g)) := by
    have hfun : (fun g => φ ((kG).symm g)) = (ψ : Gₐ → ℂ) ∘
        (fun g => kG x⁻¹ * g * kG x) := by
      funext g
      change ψ (kG (x⁻¹ * (kG).symm g * (x⁻¹)⁻¹)) = ψ (kG x⁻¹ * g * kG x)
      simp only [inv_inv, map_mul kG, ContinuousMulEquiv.apply_symm_apply]
    rw [hfun]
    exact hψ.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const)
  have hTpsi : T ψ = (c' : ℂ) • continuousParabolicConstantTerm B K (ν.prod κ)
      (archimedeanSquareWeight B) ψ := by
    ext y
    rw [hTf]
    rfl
  have hs : 0 < (c' : ℝ) * (c : ℝ) := mul_pos (by exact_mod_cast hc') (by exact_mod_cast hc)
  refine ⟨φ, f, β, κ, (c' : ℝ) * (c : ℝ), hκ, hs, hMatch, hφ, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : (fun t => f ((eH).symm t)) = (T ψ : M → ℂ) := by
      funext t
      change T ψ (eH ((eH).symm t)) = _
      rw [(eH).apply_symm_apply]
    rw [hf, hTpsi]
    have hfun : leviExtension B
        ((c' : ℂ) • continuousParabolicConstantTerm B K (ν.prod κ) (archimedeanSquareWeight B) ψ) =
        fun z => (c' : ℂ) * leviExtension B
          (continuousParabolicConstantTerm B K (ν.prod κ) (archimedeanSquareWeight B) ψ) z := by
      funext z
      by_cases hz : z ∈ leviUnitTuples B
      · obtain ⟨t, rfl⟩ := exists_eq_of_mem_leviUnitTuples B hz
        rw [leviExtension_val, leviExtension_val]
        rfl
      · simp [leviExtension, leviUnitTuples] at hz ⊢
    rw [hfun]
    exact contDiffOn_const.mul hSM
  · intro y
    change T ψ (eH y) = _
    rw [hTpsi, hSquare]
    change (c' : ℂ) * ((c : ℂ) * compactAverageCorrelation μM (κ.prod κ) β' (eH y)) = _
    rw [compactAverageCorrelation_apply, ← mul_assoc, Complex.ofReal_mul]
    congr 1
    have hMap : (κ.prod κ).prod μM = Measure.map eP ((κ.prod κ).prod μH) := by
      change (κ.prod κ).prod (μH.map eH) = Measure.map (Prod.map id eH) ((κ.prod κ).prod μH)
      let : SecondCountableTopology H := (eH).toHomeomorph.secondCountableTopology
      let : LocallyCompactSpace H := (eH).toHomeomorph.isClosedEmbedding.locallyCompactSpace
      have heM : Measurable (eH : H → M) := (eH).continuous.measurable
      simpa only [Measure.map_id] using
        (Measure.map_prod_map (κ.prod κ) μH measurable_id heM)
    let I : Q × M → ℂ := fun z => conj (β' z) * β' (z.1, z.2 * eH y)
    have hI : Continuous I := (Complex.continuous_conj.comp β'.continuous).mul
      (β'.continuous.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const)))
    change (∫ z, I z ∂(κ.prod κ).prod μM) = _
    rw [hMap, integral_map eP.measurable.aemeasurable hI.aestronglyMeasurable]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change conj (β' (z.1, eH z.2)) * β' (z.1, eH z.2 * eH y) =
      conj (β' (z.1, eH z.2)) * β' (z.1, eH (z.2 * y))
    rw [map_mul]
  · intro y
    exact hPos (eH y)
  · change 0 < (β' ((1, 1), eH (1 : H))).re
    rwa [map_one]
  · intro y hy
    apply hSupp (eH y)
    exact fun h => hy ((eH).symm_apply_apply y ▸ h)

end Langlands.TraceFormula
