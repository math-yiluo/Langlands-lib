import Langlands.TraceFormula.CyclicInductionInfiniteSplitSquares
import Langlands.TraceFormula.CompactCorrelationTensor
import Langlands.TraceFormula.SmallCompactCorrelationTrace

/-! # Simultaneous archimedean trace detection by matched tests -/

noncomputable section

open MeasureTheory Topology Filter ComplexConjugate
open scoped CompactlySupported TensorProduct Langlands.TraceFormula.PlaceCompletion
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.BaseChange Langlands.GeneralLinear Langlands.Hecke
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.JacquetLanglands

namespace Langlands.TraceFormula

universe u uG uI uV

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private local instance completionGLSecondCountable {F : Type u} [Field F]
    (p : InfinitePlace F) (n : ℕ) : SecondCountableTopology (GeneralLinear n p.Completion) := by
  let : SecondCountableTopology p.Completion := infiniteCompletion_secondCountableTopology F p
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) p.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → p.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) p.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

private local instance completionGLLocallyCompact {F : Type u} [Field F]
    (p : InfinitePlace F) (n : ℕ) : LocallyCompactSpace (GeneralLinear n p.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) p.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → p.Completion))
  infer_instance

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ}

set_option hygiene false in local notation "I" => InfinitePlace K
set_option hygiene false in local notation "Fᵥ" p => placeCompletion K (Sum.inl p)
set_option hygiene false in local notation "Eᵥ" p => LocalBaseChangeAlgebra K L (Sum.inl p)
set_option hygiene false in local notation "Gᵥ" p => GeneralLinear (m * d) (Fᵥ p)
set_option hygiene false in local notation "Hᵥ" p => GeneralLinear m (Eᵥ p)

variable [∀ p : I, MeasurableSpace (Gᵥ p)] [∀ p : I, BorelSpace (Gᵥ p)]
  [∀ p : I, MeasurableSpace (Hᵥ p)] [∀ p : I, BorelSpace (Hᵥ p)]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (e : G ≃ₜ* InfiniteAdelicGL L m)
  {J : Type uI} [Finite J] {V : J → Type uV}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)] [∀ j, CompleteSpace (V j)]
  (π : ∀ j, G →* (V j →L[ℂ] V j)) (hn : ∀ j g x, ‖π j g x‖ = ‖x‖)
  (hπ : ∀ j (x : V j), Continuous (fun g => π j g x))

set_option hygiene false in local notation "A[" μ "," j "," f "," hf "]" =>
  integratedIsometricAction μ (π j) (hn j) (fun x => (hπ j x).aestronglyMeasurable) f hf

/-- Smooth matched tests whose upper tensor has positive trace in every
trace-class action from a finite family of nonzero unitary representations. -/
def CyclicInductionInfiniteTraceDetectionStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] {m d : ℕ} [∀ p : I, MeasurableSpace (Gᵥ p)] [∀ p : I, BorelSpace (Gᵥ p)]
    [∀ p : I, MeasurableSpace (Hᵥ p)] [∀ p : I, BorelSpace (Hᵥ p)] {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (e : G ≃ₜ* InfiniteAdelicGL L m) {J : Type uI} [Finite J]
    {V : J → Type uV} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]
    [∀ j, CompleteSpace (V j)] (π : ∀ j, G →* (V j →L[ℂ] V j)) (hn : ∀ j g x, ‖π j g x‖ = ‖x‖)
    (hπ : ∀ j (x : V j), Continuous (fun g => π j g x)) (b : Module.Basis (Fin d) K L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (σ : L ≃ₐ[K] L) (e₀ : L)
    (ϖ : ∀ p : I, (Gᵥ p) →* Circle) : Prop :=
  0 < m → IsCyclicAlgebra σ d → χ.HasPrescribedInfinityComponent 1 →
  (∀ p : I, ∃ t : (Eᵥ p) ≃ₐ[Fᵥ p] (Fin d → Fᵥ p),
    ∀ z, t (tensorFactorAut (Fᵥ p) σ z) = splitCyclicShift (Fᵥ p) d (t z)) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ → (∀ p g, ϖ p g = 1) →
  (∀ j, Nontrivial (V j)) →
  ∀ (μG : ∀ p : I, Measure (Gᵥ p)) [∀ p, (μG p).IsHaarMeasure]
    (μH : ∀ p : I, Measure (Hᵥ p)) [∀ p, (μH p).IsHaarMeasure]
    (μ : Measure G) [μ.IsHaarMeasure],
  ∃ (φ : ∀ p : I, C_c(Gᵥ p, ℂ)) (f : ∀ p : I, C_c(Hᵥ p, ℂ))
    (a : SmoothCompactKernel L m) (ha : Integrable (a.val.val ∘ e) μ),
    (∀ p, IsSmoothInfiniteLocalTest p (φ p)) ∧
    (∀ p, AreWeightedTransferMatching
      (algebraRestrictionEmbedding (show Module.Basis (Fin d) (Fᵥ p) (Eᵥ p) from
        b.baseChange (Fᵥ p)) m) (ϖ p)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p)) (μG p) (μH p) (φ p) (f p)) ∧
    (∀ g, a.val.val g = ∏ p, f p (infiniteLocalGL K L m p g)) ∧
    (∀ j, IsTraceClass A[μ, j, a.val.val ∘ e, ha] →
      ∃ s : ℝ, 0 < s ∧ operatorTrace A[μ, j, a.val.val ∘ e, ha] = (s : ℂ))

set_option maxHeartbeats 6500000 in
theorem cyclicInductionInfiniteTraceDetection
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (σ : L ≃ₐ[K] L) (e₀ : L) (ϖ : ∀ p : I, (Gᵥ p) →* Circle) :
    CyclicInductionInfiniteTraceDetectionStatement e π hn hπ b χ hχ σ e₀ ϖ := by
  classical
  intro hm hσ hχArch hSplit he₀ hEig hϖ hV μG _ μH _ μ _
  let coords := e.trans (infiniteWeilProductCoordinates K L m)
  let : ∀ p : I, SecondCountableTopology (Hᵥ p) := fun p =>
    (infiniteWeilMatrixCoordinates K L p m).toHomeomorph.secondCountableTopology
  let : ∀ p : I, LocallyCompactSpace (Hᵥ p) := fun p =>
    (infiniteWeilMatrixCoordinates K L p m).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : LocallyCompactSpace G := coords.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : ∀ p : I, SigmaFinite (μH p) := fun p => SigmaFinite.of_isFiniteMeasureOnCompacts (μH p)
  let : SigmaFinite μ := SigmaFinite.of_isFiniteMeasureOnCompacts μ
  have hDetect j := smallCompactCorrelationTrace (π j) (hn j) (hπ j) (hV j)
  choose W hW hDetect using hDetect
  let U := ⋂ j, W j
  have hU : U ∈ 𝓝 (1 : G) := Filter.iInter_mem.mpr hW
  have hU' : coords.symm ⁻¹' U ∈ 𝓝 (1 : ∀ p : I, Hᵥ p) := by
    apply coords.symm.continuous.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 (coords.symm 1)
    rwa [map_one]
  rw [nhds_pi, Filter.mem_pi] at hU'
  obtain ⟨S, -, B, hB, hSub⟩ := hU'
  have hLocal (p : I) := cyclicInductionInfiniteSplitSquare p b χ hχ σ e₀ (ϖ p)
    hm hσ hχArch (hSplit p) he₀ hEig (hϖ p) (μG p) (μH p) (B p) (hB p)
  choose φ f P top ht2 hsc measurable borelP ν hfinite hopen hsigma β q r hr hφ hf
    hMatch hCorr hPos hOne hSupp using hLocal
  let : ∀ p : I, TopologicalSpace (P p) := top
  let : ∀ p : I, T2Space (P p) := ht2
  let : ∀ p : I, SecondCountableTopology (P p) := hsc
  let : ∀ p : I, MeasurableSpace (P p) := measurable
  let : ∀ p : I, BorelSpace (P p) := borelP
  let : ∀ p : I, IsFiniteMeasureOnCompacts (ν p) := hfinite
  let : ∀ p : I, (ν p).IsOpenPosMeasure := hopen
  let : ∀ p : I, SigmaFinite (ν p) := hsigma
  let a : SmoothCompactKernel L m :=
    ⟨⟨infiniteLocalProduct K L m fun p => f p,
        prod_mem_smoothFunctions L m Finset.univ _ fun p _ => hf p⟩,
      hasCompactSupport_infiniteLocalProduct fun p => (f p).hasCompactSupport⟩
  have ha : Integrable (a.val.val ∘ e) μ :=
    ((kernelToContinuousMap L m a).continuous.comp e.continuous).integrable_of_hasCompactSupport
      (a.property.comp_homeomorph e.toHomeomorph)
  let F := compactCorrelationTensor coords β
  have hTensor := compactCorrelationTensor_formula coords ν μH μ β
  obtain ⟨c, hc, hTensor⟩ := hTensor
  have hFormula (g : G) : a.val.val (e g) =
      (((∏ p, r p) * c : ℝ) : ℂ) * compactAverageCorrelation μ (Measure.pi ν) F g := by
    change (∏ p, f p (coords g p)) = _
    calc
      _ = ∏ p, (r p : ℂ) * compactAverageCorrelation (μH p) (ν p) (β p) (coords g p) :=
        Finset.prod_congr rfl fun p _ => hCorr p _
      _ = _ := by
        rw [Finset.prod_mul_distrib, hTensor g, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]
  have hSlice (g : G) : F (q, g) =
      ((∏ p, (β p (q p, coords g p)).re : ℝ) : ℂ) :=
    prod_eq_ofReal_prod_re _ _ fun p _ => (hPos p _).2
  have hSlicePos g : 0 ≤ (F (q, g)).re ∧ (F (q, g)).im = 0 := by
    rw [hSlice, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.prod_nonneg fun p _ => (hPos p _).1, rfl⟩
  have hSliceOne : 0 < (F (q, (1 : G))).re := by
    rw [hSlice, Complex.ofReal_re]
    simp only [map_one, Pi.one_apply]
    exact Finset.prod_pos fun p _ => hOne p
  have hSliceSupp (g : G) (hg : g ∉ U) : F (q, g) = 0 := by
    by_contra hne
    have hmem : coords g ∈ S.pi B := fun p _ => by
      by_contra hp
      exact hne (Finset.prod_eq_zero (Finset.mem_univ p) (hSupp p _ hp))
    apply hg
    simpa only [Set.mem_preimage, coords.symm_apply_apply] using hSub hmem
  refine ⟨φ, f, a, ha, hφ, hMatch, fun _ => rfl, fun j htc => ?_⟩
  exact hDetect j μ (Measure.pi ν) F q hSlicePos hSliceOne
    (fun g hg => hSliceSupp g fun h => hg (Set.mem_iInter.mp h j))
    (a.val.val ∘ e) ha ((∏ p, r p) * c) (mul_pos (Finset.prod_pos fun p _ => hr p) hc)
    hFormula htc

end Langlands.TraceFormula
