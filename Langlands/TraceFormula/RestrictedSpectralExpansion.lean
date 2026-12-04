import Langlands.Analysis.CompressionSubspace
import Langlands.TraceFormula.RestrictedTraceSummand

/-! # Spectral sums for adelic tests with Hecke-corner factors -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.HarmonicAnalysis Langlands.Hecke

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  {U : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}
  {hU : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p)))}
  {μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p))}
  [∀ p, (μp p).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F G)}

local notation "Place" => Langlands.Global.FinitePlace F
local notation "Gₚ" => fun p : Place => PlaceGroupPoints F G (Sum.inr p)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "G𝔸" => AdelicGroupPoints F G
local notation "L²" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Corner" => fun p : Place => HeckeAlgebra.Corner (μp p) (U p) (hU p)

namespace RestrictedTraceSummand

variable {P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace P]
  (A : RestrictedTraceSummand hG U hU μp μinf P)

/-- The number of linearly independent vectors fixed by the designated compact open subgroup. -/
abbrev fixedDim (p : Place) : ℕ :=
  Module.finrank ℂ (fixedVectors (A.ρ p) (U p).toSubgroup)

/-- Every omitted local factor has a fixed line. -/
def HasFixedLinesOutside (Ω : Finset Place) : Prop :=
  ∀ p ∉ Ω, A.fixedDim p = 1

/-- The integrated archimedean operator of the summand. -/
def infiniteOperator (finf : G∞ → ℂ) (hinf : Integrable finf μinf) : A.H →L[ℂ] A.H :=
  integratedIsometricAction μinf A.σ A.norm_apply A.measurable_orbit finf hinf

/-- The coefficient of the summand with the displayed factors at `Ω` held fixed. -/
def spectralWeight (Ω : Finset Place) (finf : G∞ → ℂ) (hinf : Integrable finf μinf)
    (fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) : ℂ :=
  (A.scale : ℂ) * operatorTrace (A.infiniteOperator finf hinf) *
    ∏ p ∈ Ω, Character.distribution (μp p) (A.ρ p) (A.admissible p) (fs p)

end RestrictedTraceSummand

section Expansion

variable {I : Type} {P : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  [∀ i, CompleteSpace (P i)] (A : ∀ i, RestrictedTraceSummand hG U hU μp μinf (P i))

open scoped Classical

local notation "Added" => fun (Ω : Finset Place) (T : Finset {p : Place // p ∉ Ω}) =>
  Ω ∪ Finset.map (Function.Embedding.subtype (· ∉ Ω)) T
local notation "Rf" => fun i f hf =>
  Submodule.orthogonalProjectionOnto (P i) ∘L canonicalIntegratedAction F G hG f hf ∘L
    Submodule.subtypeL (P i)

/-- The spectral sum of the compressions at a restricted test is supported on summands
with fixed lines outside `Ω`. The coefficient uses the fixed test `fs₀` at the places
in `Ω`, and the Hecke characters account for the added corner tests. -/
theorem hasSum_restrictedSpectralWeights (Ω : Finset Place) (T : Finset {p : Place // p ∉ Ω})
    (hμ : ∀ p ∉ Ω, μp p (U p : Set (Gₚ p)) = 1)
    (hd : ∀ i p, p ∉ Ω → (A i).fixedDim p ≤ 1)
    (finf : G∞ → ℂ) (hinf : Integrable finf μinf)
    (hσ : ∀ i, IsTraceClass ((A i).infiniteOperator finf hinf))
    (fs₀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) (hfs : ∀ p ∈ Ω, fs p = fs₀ p)
    (a : (p : {p : Place // p ∉ Ω}) → Corner p)
    (ha : ∀ p ∈ T, fs p = Character.cornerTest (μp p) (U p) (hU p) (a p))
    (hf : Integrable (restrictedAdelicTest U (Added Ω T) finf fs) (Measure.haar : Measure G𝔸))
    (hRf : ∀ i, IsTraceClass (Rf i _ hf))
    {s : ℂ} (hsum : HasSum (fun i => operatorTrace (Rf i _ hf)) s) :
    HasSum (fun i : {i : I // (A i).HasFixedLinesOutside Ω} =>
      (A i).spectralWeight Ω finf hinf fs₀ *
        ∏ p ∈ T, (A i).character p (i.2 p p.2) (a p)) s := by
  classical
  let a' (p : Place) : Corner p := if hp : p ∈ Ω then 1 else a ⟨p, hp⟩
  have ha' (p : {p : Place // p ∉ Ω}) : a' p = a p := dite_eq_right p.2
  let χ (i : I) (p : Place) : ℂ :=
    if h : (A i).fixedDim p = 1 then (A i).character p h (a' p) else 0
  have h := hasSum_trace_restrictedAdelicTest_corner hG U hU μp
    (fun i => (A i).ρ) (fun i => (A i).admissible) P Ω T (fun i => (A i).bad)
    hμ hd (fun i => (A i).fixed_line) finf
    (fun i => ((A i).scale : ℂ) * operatorTrace ((A i).infiniteOperator finf hinf))
    (fun i S hS => (A i).trace_factor S hS finf hinf (hσ i))
    fs a' χ (fun p hp => by rw [ha' p]; exact ha p hp)
    (fun i p _ hp x => by
      rw [show χ i p = (A i).character p hp (a' p) from dite_eq_left hp]
      exact (A i).character_on_factor p hp (a' p) x)
    hf hRf hsum
  refine h.congr_fun fun i => ?_
  have hΩ : ∏ p ∈ Ω, Character.distribution (μp p) ((A i).ρ p) ((A i).admissible p) (fs p) =
      ∏ p ∈ Ω, Character.distribution (μp p) ((A i).ρ p) ((A i).admissible p) (fs₀ p) :=
    Finset.prod_congr rfl fun p hp => by rw [hfs p hp]
  have hT : ∏ p ∈ T, χ i p = ∏ p ∈ T, (A i).character p (i.2 p p.2) (a p) :=
    Finset.prod_congr rfl fun p _ => by
      rw [show χ i p = (A i).character p (i.2 p p.2) (a' p) from dite_eq_left (i.2 p p.2), ha' p]
  rw [RestrictedTraceSummand.spectralWeight, hΩ, hT]

/-- On a Hilbert sum decomposition of the full quotient, the restricted spectral sum
is the trace of its canonical integrated action. -/
theorem hasSum_restrictedSpectralWeights_full
    (hP : IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ))
    (Ω : Finset Place) (T : Finset {p : Place // p ∉ Ω})
    (hμ : ∀ p ∉ Ω, μp p (U p : Set (Gₚ p)) = 1)
    (hd : ∀ i p, p ∉ Ω → (A i).fixedDim p ≤ 1)
    (finf : G∞ → ℂ) (hinf : Integrable finf μinf)
    (hσ : ∀ i, IsTraceClass ((A i).infiniteOperator finf hinf))
    (fs₀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) (hfs : ∀ p ∈ Ω, fs p = fs₀ p)
    (a : (p : {p : Place // p ∉ Ω}) → Corner p)
    (ha : ∀ p ∈ T, fs p = Character.cornerTest (μp p) (U p) (hU p) (a p))
    (hf : Integrable (restrictedAdelicTest U (Added Ω T) finf fs) (Measure.haar : Measure G𝔸))
    (hB : IsTraceClass (canonicalIntegratedAction F G hG _ hf)) :
    HasSum (fun i : {i : I // (A i).HasFixedLinesOutside Ω} =>
      (A i).spectralWeight Ω finf hinf fs₀ *
        ∏ p ∈ T, (A i).character p (i.2 p p.2) (a p))
      (operatorTrace (canonicalIntegratedAction F G hG _ hf)) :=
  hasSum_restrictedSpectralWeights A Ω T hμ hd finf hinf hσ fs₀ fs hfs a ha hf
    (fun i => isTraceClass_compression (P i) _ hB)
    (hilbertSum_trace_hasSum P hP _ hB).2

/-- On a Hilbert sum decomposition of the discrete spectrum, the restricted spectral sum
is the trace of the canonical integrated action compressed to that spectrum. -/
theorem hasSum_restrictedSpectralWeights_discrete
    [∀ i, CompleteSpace (Submodule.comap (discreteSpectrum F G hG).subtype (P i))]
    (hPD : ∀ i, P i ≤ discreteSpectrum F G hG)
    (hP : IsHilbertSum ℂ (fun i => Submodule.comap (discreteSpectrum F G hG).subtype (P i))
      (fun i => (Submodule.comap (discreteSpectrum F G hG).subtype (P i)).subtypeₗᵢ))
    (Ω : Finset Place) (T : Finset {p : Place // p ∉ Ω})
    (hμ : ∀ p ∉ Ω, μp p (U p : Set (Gₚ p)) = 1)
    (hd : ∀ i p, p ∉ Ω → (A i).fixedDim p ≤ 1)
    (finf : G∞ → ℂ) (hinf : Integrable finf μinf)
    (hσ : ∀ i, IsTraceClass ((A i).infiniteOperator finf hinf))
    (fs₀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) (hfs : ∀ p ∈ Ω, fs p = fs₀ p)
    (a : (p : {p : Place // p ∉ Ω}) → Corner p)
    (ha : ∀ p ∈ T, fs p = Character.cornerTest (μp p) (U p) (hU p) (a p))
    (hf : Integrable (restrictedAdelicTest U (Added Ω T) finf fs) (Measure.haar : Measure G𝔸))
    (hB : IsTraceClass (canonicalDiscreteIntegratedAction F G hG _ hf)) :
    HasSum (fun i : {i : I // (A i).HasFixedLinesOutside Ω} =>
      (A i).spectralWeight Ω finf hinf fs₀ *
        ∏ p ∈ T, (A i).character p (i.2 p p.2) (a p))
      (operatorTrace (canonicalDiscreteIntegratedAction F G hG _ hf)) := by
  have h := hilbertSum_trace_hasSum_comap (discreteSpectrum F G hG) P hPD hP
    (canonicalIntegratedAction F G hG _ hf) hB
  exact hasSum_restrictedSpectralWeights A Ω T hμ hd finf hinf hσ fs₀ fs hfs a ha hf h.1 h.2

/-- If the full integrated action has range in a closed invariant subspace, its trace
is the restricted spectral sum over an irreducible Hilbert decomposition of that subspace. -/
theorem hasSum_restrictedSpectralWeights_of_range
    (D : Submodule ℂ L²) [CompleteSpace D]
    [∀ i, CompleteSpace (Submodule.comap D.subtype (P i))]
    (hPD : ∀ i, P i ≤ D)
    (hP : IsHilbertSum ℂ (fun i => Submodule.comap D.subtype (P i))
      (fun i => (Submodule.comap D.subtype (P i)).subtypeₗᵢ))
    (Ω : Finset Place) (T : Finset {p : Place // p ∉ Ω})
    (hμ : ∀ p ∉ Ω, μp p (U p : Set (Gₚ p)) = 1)
    (hd : ∀ i p, p ∉ Ω → (A i).fixedDim p ≤ 1)
    (finf : G∞ → ℂ) (hinf : Integrable finf μinf)
    (hσ : ∀ i, IsTraceClass ((A i).infiniteOperator finf hinf))
    (fs₀ fs : ∀ p : Place, SchwartzBruhat (Gₚ p)) (hfs : ∀ p ∈ Ω, fs p = fs₀ p)
    (a : (p : {p : Place // p ∉ Ω}) → Corner p)
    (ha : ∀ p ∈ T, fs p = Character.cornerTest (μp p) (U p) (hU p) (a p))
    (hf : Integrable (restrictedAdelicTest U (Added Ω T) finf fs) (Measure.haar : Measure G𝔸))
    (hB : IsTraceClass (canonicalIntegratedAction F G hG _ hf))
    (hRange : ∀ x, canonicalIntegratedAction F G hG _ hf x ∈ D) :
    HasSum (fun i : {i : I // (A i).HasFixedLinesOutside Ω} =>
      (A i).spectralWeight Ω finf hinf fs₀ *
        ∏ p ∈ T, (A i).character p (i.2 p p.2) (a p))
      (operatorTrace (canonicalIntegratedAction F G hG _ hf)) := by
  obtain ⟨hcomp, htrace⟩ := compression_trace_of_range D
    (canonicalIntegratedAction F G hG _ hf) hB hRange
  have h := hilbertSum_trace_hasSum_comap D P hPD hP
    (canonicalIntegratedAction F G hG _ hf) hcomp
  exact hasSum_restrictedSpectralWeights A Ω T hμ hd finf hinf hσ fs₀ fs hfs a ha hf h.1
    (htrace ▸ h.2)

end Expansion

end Langlands.TraceFormula
