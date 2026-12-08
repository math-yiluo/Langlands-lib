import Langlands.BaseChange.ArchimedeanParabolicCorrelation
import Langlands.BaseChange.SmoothParabolicConstantTerm
import Langlands.Representation.Archimedean.GardingKernelOperations
import Langlands.TraceFormula.CompactCorrelationTrace

/-! # Small archimedean convolution squares and their constant terms -/

noncomputable section

open MeasureTheory Topology ComplexConjugate
open scoped NNReal ENNReal CompactlySupported ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.TraceFormula

open Langlands.Archimedean Langlands.BaseChange Langlands.GeneralLinear

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {F : Type u} [RCLike F] {n : ℕ} (B : BlockShape n)
  (K : Subgroup (GeneralLinear n F)) [CompactSpace K]

local notation "G" => GeneralLinear n F
local notation "M" => B.Levi F
local notation "U" => B.unipotentRadical F
local notation "ιM" => B.leviEmbedding F
local notation "ιU" => (fun u : U => ((u : B.parabolic F) : G))
local notation "d" => archimedeanLeviHalfModulus B
local notation "Mat" => Matrix (Fin n) (Fin n) F

private local instance generalLinearBorelMeasurable (k : ℕ) :
    MeasurableSpace (GeneralLinear k F) := borel _
private local instance generalLinearBorel (k : ℕ) : BorelSpace (GeneralLinear k F) := ⟨rfl⟩
private local instance generalLinearLC (k : ℕ) :
    LocallyCompactSpace (GeneralLinear k F) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → F))
  exact Units.isOpenEmbedding_val.locallyCompactSpace
private local instance generalLinearSC (k : ℕ) :
    SecondCountableTopology (GeneralLinear k F) := by
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) F) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → F))
  exact Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private local instance : SecondCountableTopology (B.parabolic F) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : SecondCountableTopology (B.unipotentRadical F) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : SecondCountableTopology (B.Levi F) := inferInstanceAs
  (SecondCountableTopology (∀ i, GeneralLinear (B.size i) F))
private local instance : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
private local instance : MeasurableSpace F := borel _
private local instance : BorelSpace F := ⟨rfl⟩

variable (ν : Measure (B.unipotentRadical F))

set_option maxHeartbeats 2500000 in
/-- A small smooth ambient bump can be chosen so the identity section of its
normalized radical kernel is nonnegative, positive at identity and supported
in a prescribed Levi identity neighborhood. -/
theorem exists_smallRadicalKernel [ν.IsHaarMeasure] (W : Set M) (hW : W ∈ 𝓝 (1 : M)) :
    ∃ α : C_c(G, ℂ), ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ α ∧
      (∀ a, 0 ≤ (normalizedLeviRadicalKernel B K ν α ((1, 1), a)).re ∧
        (normalizedLeviRadicalKernel B K ν α ((1, 1), a)).im = 0) ∧
      0 < (normalizedLeviRadicalKernel B K ν α ((1, 1), 1)).re ∧
      (∀ a ∉ W, normalizedLeviRadicalKernel B K ν α ((1, 1), a) = 0) := by
  let j : U × M → G := fun p => ιU p.1 * ιM p.2
  have hj : IsClosedEmbedding j := (B.isClosed_parabolic F).isClosedEmbedding_subtypeVal.comp
    (B.decompositionHomeomorph F).symm.isClosedEmbedding
  have hn : Prod.snd ⁻¹' W ∈ 𝓝 ((1 : U), (1 : M)) := continuous_snd.continuousAt hW
  rw [hj.isInducing.nhds_eq_comap] at hn
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp hn
  have hV₁ : V ∈ 𝓝 (1 : G) := by
    simpa [j] using hV
  obtain ⟨O, hOV, hO, h1⟩ := mem_nhds_iff.mp hV₁
  obtain ⟨C, hC, hC₁, hCO⟩ := exists_compact_subset hO h1
  obtain ⟨f, hfS, hfD, hfN⟩ := isOpen_interior.exists_contMDiff_support_eq
    (n := (⊤ : ℕ∞)) (matrixModel F n) (s := interior C)
  have hfC : tsupport f ⊆ C := closure_minimal (by rw [hfS]; exact interior_subset) hC.isClosed
  have hfComp : HasCompactSupport f := hC.of_isClosed_subset (isClosed_tsupport _) hfC
  have hf1 : f 1 ≠ 0 := by
    rw [← hfS] at hC₁
    exact hC₁
  let α : C_c(G, ℂ) := ⟨⟨fun g => (f g : ℂ), Complex.continuous_ofReal.comp hfD.continuous⟩,
    hfComp.comp_left Complex.ofReal_zero⟩
  have hα : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ α := Complex.ofRealCLM.contDiff.contMDiff.comp hfD
  let J (a : M) := ∫ u, f (ιU u * ιM a) ∂ν
  have hF (a : M) : normalizedLeviRadicalKernel B K ν α ((1, 1), a) = (((d a)⁻¹ * J a : ℝ) : ℂ) := by
    rw [normalizedLeviRadicalKernel_apply]
    simp only [OneMemClass.coe_one, one_mul, mul_one]
    change (d a : ℂ)⁻¹ * (∫ u, (f (ιU u * ιM a) : ℂ) ∂ν) = _
    rw [integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
  have hPos : 0 < J 1 := by
    let e := ParabolicConstantTerm.isClosedEmbedding_radicalVal (E := F) B
    have hc : Continuous (fun u => f (ιU u)) := hfD.continuous.comp e.continuous
    change 0 < ∫ u, f (ιU u * ιM (1 : M)) ∂ν
    simp only [map_one, mul_one]
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : U)) hc
      (hfComp.comp_isClosedEmbedding e) (fun u => hfN (ιU u)) hf1
  refine ⟨α, hα, fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hF, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (inv_nonneg.mpr (archimedeanLeviHalfModulus_pos B a).le)
      (integral_nonneg (fun _ => hfN _)), rfl⟩
  · rw [hF, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (archimedeanLeviHalfModulus_pos B _)) hPos
  · have hJ : J a = 0 := by
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro u
      by_contra hu
      have hfV : j (u, a) ∈ V := hOV (hCO (hfC (subset_tsupport _ hu)))
      exact ha (hVW hfV)
    simp [hF, hJ]

variable (μG : Measure (GeneralLinear n F)) (μM : Measure (B.Levi F)) (κ : Measure K)

set_option hygiene false in local notation "j" =>
  (fun p : (M × U) × K => (p.2 : G) * ιU p.1.2 * ιM p.1.1)

/-- The archimedean half-modulus as a continuous complex weight on the Levi. -/
def archimedeanSquareWeight : C(M, ℂ) :=
  ⟨fun m => (d m : ℂ), Complex.continuous_ofReal.comp (continuous_archimedeanLeviHalfModulus B)⟩

set_option maxHeartbeats 3500000 in
/-- With Haar measure in compact-radical-Levi coordinates, a smooth lower square
has a smooth normalized constant term that is a positive multiple of a compact
average of Levi autocorrelations. The original kernel in this average is the
normalized radical integral of the lower bump. -/
def ArchimedeanParabolicSquareStatement [ν.IsHaarMeasure] [κ.IsHaarMeasure]
    [μG.IsHaarMeasure] [μG.IsInvInvariant] [μG.IsMulRightInvariant] [μM.IsHaarMeasure]
    [SFinite μG] [SFinite μM] [SFinite ν] [SFinite κ] : Prop :=
  ∀ (c : ℝ≥0), 0 < c → μG = c • Measure.map j ((μM.prod ν).prod κ) →
  ∀ α : C_c(G, ℂ), ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ α →
    ∃ φ : C_c(G, ℂ), ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ φ ∧
      (∀ g, φ g = ∫ x, conj (α x) * α (x * g) ∂μG) ∧
      ContDiffOn ℝ ∞ (leviExtension B
        (continuousParabolicConstantTerm B K (ν.prod κ) (archimedeanSquareWeight B) φ)) (leviUnitTuples B) ∧
      continuousParabolicConstantTerm B K (ν.prod κ) (archimedeanSquareWeight B) φ =
        (c : ℂ) • compactAverageCorrelation μM (κ.prod κ) (normalizedLeviRadicalKernel B K ν α)

variable [ν.IsHaarMeasure] [κ.IsHaarMeasure] [μG.IsHaarMeasure] [μG.IsInvInvariant]
  [μG.IsMulRightInvariant] [μM.IsHaarMeasure] [SFinite μG] [SFinite μM] [SFinite ν] [SFinite κ]

set_option maxHeartbeats 4200000 in
theorem archimedeanParabolicSquare : ArchimedeanParabolicSquareStatement B K ν μG μM κ := by
  intro c hc hG α hα
  let a : smoothCompactKernels Mat G := ⟨α, hα, α.hasCompactSupport⟩
  let t := gardingKernelConvolution μG (adjointGardingKernel a) a
  let φ : C_c(G, ℂ) := ⟨⟨t.val, t.property.1.continuous⟩, t.property.2⟩
  have hφ (g : G) : φ g = ∫ x, conj (α x) * α (x * g) ∂μG := by
    change (∫ x, conj (α x⁻¹) * α (x⁻¹ * g) ∂μG) = _
    exact integral_inv_eq_self (fun x => conj (α x) * α (x * g)) μG
  have hSmooth := contDiffOn_leviExtension_continuousParabolicConstantTerm B K (ν.prod κ)
    (archimedeanSquareWeight B) (contDiffOn_leviExtension_halfModulus B) φ t.property.1
  refine ⟨φ, t.property.1, hφ, hSmooth, ?_⟩
  ext m
  let R := normalizedLeviRadicalKernel B K ν α
  let f : U × K → ℂ := fun p => φ ((p.2 : G)⁻¹ * (ιM m * ιU p.1) * (p.2 : G))
  have hf : Integrable f (ν.prod κ) :=
    (continuous_constantTermIntegrand B K φ m).integrable_of_hasCompactSupport
      (hasCompactSupport_constantTermIntegrand B K φ m)
  let J : (K × K) × M → ℂ := fun p => conj (R p) * R (p.1, p.2 * m)
  have hJ : Integrable J ((κ.prod κ).prod μM) := by
    have hc₁ : Continuous (fun p => conj (R p)) := Complex.continuous_conj.comp R.continuous
    have hc₂ : Continuous (fun p : (K × K) × M => R (p.1, p.2 * m)) :=
      R.continuous.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
    exact (hc₁.mul hc₂).integrable_of_hasCompactSupport
      (R.hasCompactSupport.comp_left (map_zero (starRingEnd ℂ))).mul_right
  have hJ' : Integrable (fun p : K × K => ∫ a, J (p, a) ∂μM) (κ.prod κ) := hJ.integral_prod_left
  change (d m : ℂ) * (∫ p, f p ∂ν.prod κ) = (c : ℂ) * compactAverageCorrelation μM (κ.prod κ) R m
  rw [integral_prod_symm f hf, ← integral_const_mul, compactAverageCorrelation_apply]
  change _ = (c : ℂ) * ∫ p, J p ∂(κ.prod κ).prod μM
  rw [integral_prod J hJ, integral_prod_symm _ hJ', ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  simp only [f, hφ]
  exact archimedeanParabolicCorrelation B K ν μG μM κ c hc hG α k m

end Langlands.TraceFormula
