import Langlands.Automorphic.Unramified.CyclicCuspidalFiberCardinality
import Langlands.Automorphic.Unramified.SatakeWeakBaseChangeComparison
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Character.Basic
import Langlands.TraceFormula.SeparatedFactoredTraceComparison

/-! # Local cuspidal trace sums from factored Hecke expansions -/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified
open Langlands.Global Langlands.HarmonicAnalysis
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

universe uF uE uV uW uX uI uJ uH

local instance cuspidalHeckeTraceRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance cuspidalHeckeTraceContinuousAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance cuspidalHeckeTraceSmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance cuspidalHeckeTraceFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance cuspidalHeckeTraceLocalSpaceAddCommGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} (A : LocalRealization F n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

section ComparisonData

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {r : ℕ} (v : FinitePlace F)

variable [T2Space (GeneralLinear (r + 1) (v.adicCompletion F))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
  [MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
  [BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F))]

/-- Uniform Hecke-weighted trace expansions whose separated fibres have actual
cuspidal trace factors at `v`. The index `i₀` is the only twisted summand carrying
its family of Hecke characters outside the displayed finite set. Each ordinary
summand on that fibre has a genuine spectral presentation and matches the fixed
upper presentation under the Satake base change maps on a cofinite set. -/
def HasCuspidalHeckeTraceComparison
    (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion F))) [μ.IsHaarMeasure]
    {X : Type uX} (f : X → SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F)))
    (twisted : X → ℂ) : Prop :=
  ∃ (I : Type uI) (J : Type uJ) (B : Finset (FinitePlace F))
    (H : {p : FinitePlace F // p ∉ B} → Type uH)
    (_ : ∀ p, Semiring (H p)) (_ : ∀ p, Algebra ℂ (H p)),
    let V := {p : FinitePlace F // p ∉ B}
    ∃ (χ : I ⊕ J → (p : V) → H p →ₐ[ℂ] ℂ)
      (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
      (∀ (p : V) (h : H p), ∃ C : ℝ, ∀ i, ‖χ i p h‖ ≤ C) ∧
      (∀ (p : V) (h : H p), ∃ h' : H p, ∀ i, χ i p h' = starRingEnd ℂ (χ i p h)) ∧
      (∀ (x : X) (S : Finset V) (h : (p : V) → H p), ∃ A B : ℂ,
        HasSum (fun i => upper i x * ∏ p ∈ S, χ (.inl i) p (h p)) A ∧
        HasSum (fun j => lower j x * ∏ p ∈ S, χ (.inr j) p (h p)) B ∧ A = c * B) ∧
      ∃ i₀ : I, (∀ i : I, (∀ p, χ (.inl i) p = χ (.inl i₀) p) → i = i₀) ∧
      let J₀ := HeckeCharacterFiber (fun j => χ (.inr j)) (χ (.inl i₀))
      ∃ (S : J₀ → CuspidalOperatorRealization F r)
        (D : ∀ j, CuspidalSpectralPresentation.{uF, uV} (S j))
        (hπ : ∀ j, Langlands.IsAdmissible ((D j).localComponent v).representation)
        (a : ℂ) (b : J₀ → ℂ),
        Function.Injective (fun j => (S j).isoClass) ∧
        (∀ j, HasUnitaryCentralCharacter (S j) ∧ ((D j).localComponent v).IsIrreducible ∧
          HasMatchingBaseChangeSatakeCharacters F E r (D j).spectralSystem P.spectralSystem) ∧
        a ≠ 0 ∧
        (∀ x, upper i₀ x = a * twisted x) ∧
        (∀ j : J₀, ∀ x, lower j.1 x =
          b j * Character.distribution μ ((D j).localComponent v).representation (hπ j) (f x))

end ComparisonData

/-- The cyclic cuspidal fibre theorem converts factored Hecke expansions with
actual spectral presentations into a finite local trace comparison. -/
def CuspidalHeckeTraceAssemblyStatement : Prop :=
  CyclicCuspidalFiberStatement.{uF, uE, uV, uV} →
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (r : ℕ) (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (v : FinitePlace F),
    letI : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
      (CompletionPadic.topologicalData v).localField
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (v.adicCompletion F) (r + 1)
    ∀ [MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
      [BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F))]
      (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion F))) [μ.IsHaarMeasure]
      (X : Type uX) (f : X → SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F)))
      (twisted : X → ℂ),
      HasCuspidalHeckeTraceComparison.{uF, uE, uV, uW, uX, uI, uJ, uH} v T P μ f twisted →
      ∃ (k : ℕ) (S : Fin k → CuspidalOperatorRealization F r)
        (D : ∀ i, CuspidalSpectralPresentation.{uF, uV} (S i)),
        (∀ i, HasUnitaryCentralCharacter (S i) ∧
          CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}
            T.isoClass (S i).isoClass ∧
          ((D i).localComponent v).IsIrreducible ∧ ((D i).localComponent v).IsAdmissible) ∧
        ∃ (hπ : ∀ i, Langlands.IsAdmissible ((D i).localComponent v).representation)
          (a : Fin k → ℂ),
          ∀ x, twisted x = ∑ i, a i *
            Character.distribution μ ((D i).localComponent v).representation (hπ i) (f x)

set_option maxHeartbeats 450000 in
/-- Separate the selected twisted summand, identify the ordinary fibre and
enumerate it once for the whole local test family. -/
theorem cuspidalHeckeTraceAssembly :
    CuspidalHeckeTraceAssemblyStatement.{uF, uE, uV, uW, uX, uI, uJ, uH} := by
  classical
  intro hFiber F E _ _ _ _ _ _ _ _ _ r T P v
  let _ : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion F) (r + 1)
  intro _ _ μ _ X f twisted hData
  obtain ⟨I, J, B, H, _, _, χ, upper, lower, c, hbound, hconj, hsum, i₀, hi₀,
    S, D, hπ, a, b, hInj, hClasses, ha, hTw, hOrd⟩ := hData
  let V := {p : FinitePlace F // p ∉ B}
  let J₀ := HeckeCharacterFiber (fun j => χ (.inr j)) (χ (.inl i₀))
  have hBC (j : J₀) : P.spectralSystem.IsArithmeticWeakBaseChangeOf (D j).spectralSystem :=
    (satakeWeakBaseChangeComparison F E r (D j).spectralSystem P.spectralSystem).mp
      (hClasses j).2.2
  have hProperties (j : J₀) :
      HasUnitaryCentralCharacter (S j) ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}
          T.isoClass (S j).isoClass ∧
        ((D j).localComponent v).IsIrreducible ∧ ((D j).localComponent v).IsAdmissible := by
    obtain ⟨hU, hI, _⟩ := hClasses j
    refine ⟨hU, ?_, hI, hπ j⟩
    exact (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff.{uF, uE, uV, uW}
      T (S j)).mpr ⟨D j, P, hBC j⟩
  obtain ⟨emb⟩ := cyclicCuspidalFiberCardinality hFiber F E r P.spectralSystem J₀
    (fun j => (S j).isoClass) (fun j => (D j).spectralSystem) hInj
    (fun j => (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff _ _).2 ⟨D j, rfl⟩)
    hBC
  let _ : Finite J₀ := Finite.of_injective emb emb.injective
  let ordinary (j : J₀) (x : X) : ℂ :=
    Character.distribution μ ((D j).localComponent v).representation (hπ j) (f x)
  have hSeparated : ∀ x, HasSum (fun j : J₀ => (c / a * b j) * ordinary j x) (twisted x) :=
    separatedFactoredTraceComparison X I J V H χ upper lower c
      hbound hconj hsum i₀ hi₀ a b twisted ordinary ha hTw hOrd
  obtain ⟨k, e, he⟩ := @exists_fin_trace_reindex X J₀ _ (fun j => c / a * b j)
    twisted ordinary hSeparated
  refine ⟨k, fun i => S (e i), fun i => D (e i), ?_, ?_⟩
  · intro i
    with_reducible_and_instances exact hProperties (e i)
  · refine ⟨?_, fun i => c / a * b (e i), ?_⟩
    · intro i
      with_reducible_and_instances exact hπ (e i)
    · intro x
      with_reducible_and_instances exact he x

end Langlands.TraceFormula
