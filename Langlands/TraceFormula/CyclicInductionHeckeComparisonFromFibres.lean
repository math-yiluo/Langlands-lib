import Langlands.TraceFormula.CyclicInductionCuspidalTraceAssembly
import Langlands.TraceFormula.CyclicInductionHeckeFibreExtraction
import Langlands.Automorphic.Unramified.InducedEulerGaloisInvariance
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer

/-! # The Hecke comparison for cyclic induction from Satake-labelled fibres -/


noncomputable section

universe uF uE uV uW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open Langlands.Automorphic.CuspidalOperatorRealization
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type*} [Field F] [NumberField F] {n : ℕ} {v : FinitePlace F}
    (A : LocalRealization F n v) : AddCommGroup A.Space := Submodule.addCommGroup _

section Local

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Module.Finite F E] [IsGalois F E]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {v₁ : FinitePlace F} (w₁ : FinitePlacesAbove E v₁) {l m r : ℕ}

local notation "Fv" => FiniteCompletion F v₁
local notation "Ew" => FiniteCompletion E (Subtype.val w₁)
local notation "Gv" => GeneralLinear ((m + 1) * l) Fv
local notation "Hw" => GeneralLinear (m + 1) Ew

private local instance : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
private local instance : ValuativeRel Fv := FiniteCompletion.valuativeRel v₁
private local instance : ValuativeRel Ew := FiniteCompletion.valuativeRel w₁.1
private local instance : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v₁
private local instance : IsNonarchimedeanLocalField Ew := FiniteCompletion.isNonarchimedeanLocalField w₁.1
private local instance : T2Space Gv := LocalFieldTopology.generalLinear_t2Space Fv ((m + 1) * l)
private local instance : LocallyCompactSpace Gv :=
  LocalFieldTopology.generalLinear_locallyCompactSpace Fv ((m + 1) * l)
private local instance : TotallyDisconnectedSpace Gv :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv ((m + 1) * l)
private local instance : T2Space Hw := LocalFieldTopology.generalLinear_t2Space Ew (m + 1)
private local instance : LocallyCompactSpace Hw :=
  LocalFieldTopology.generalLinear_locallyCompactSpace Ew (m + 1)
private local instance : TotallyDisconnectedSpace Hw :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Ew (m + 1)
private local instance : MeasurableSpace Gv := borel _
private local instance : BorelSpace Gv := ⟨rfl⟩
private local instance : MeasurableSpace Hw := borel _
private local instance : BorelSpace Hw := ⟨rfl⟩


open Langlands.Unramified (SphericalHeckeAlgebra Eigenvalues) in
/-- Satake-labelled factored expansions with a common Hecke comparison, an upper Galois
orbit of the inducing class with a common nonzero away coefficient, and fixed lower
κ-intertwiners give the cuspidal Hecke comparison at a place with a single place above. -/
def CyclicInductionHeckeComparisonFromFibresStatement
    (hw₁ : ∀ w, w = w₁) (σ : E ≃ₐ[F] E) (hr : r + 1 = (m + 1) * l)
    {T : CuspidalOperatorRealization E m} (P₁ : CuspidalSpectralPresentation.{uE, uW} T)
    (κ : Fvˣ →* Circle) (b : Module.Basis (Fin l) Fv Ew) (e₀ : Ew)
    (μG : Measure Gv) [μG.IsHaarMeasure] (μH : Measure Hw) [μH.IsHaarMeasure] : Prop :=
  IsCyclicAlgebra σ l →
  let θ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
  let X := CyclicInductionRegularMatchingPair (m := m) w₁ b κ θ e₀ μG μH
  let ρ : Gv →* GeneralLinear (r + 1) Fv :=
    (GeneralLinear.reindex (R := Fv) (finCongr hr)).symm.toMonoidHom
  ∀ (S : Finset (FinitePlace F)) (I : Type uE) (J : Type uF)
    (U : I → CuspidalOperatorRealization E m)
    (Q : ∀ i, CuspidalSpectralPresentation.{uE, uW} (U i))
    (Ξ : J → CuspidalOperatorRealization F r)
    (D : ∀ j, CuspidalSpectralPresentation.{uF, uV} (Ξ j)),
    let V := {p : FinitePlace F // p ∉ S}
    let H := fun p : V => SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
    letI : ∀ p : V, Semiring (H p) := fun _ => inferInstance
    letI : ∀ p : V, Algebra ℂ (H p) := fun _ => inferInstance
    ∀ (χ : I ⊕ J → (p : V) → H p →ₐ[ℂ] ℂ)
      (s : I ⊕ J → V → Eigenvalues (r + 1))
      (a : I → ℂ) (d : J → ℂ) (ordinary : I → X → ℂ) (twisted : J → X → ℂ) (c : ℂ),
    (∀ z (p : V), IsSatakeCharacter (CompletionPadic.padicField p.1) r (s z p) (χ z p)) →
    (∀ i (p : V), ∃ h : ∀ w : FinitePlacesAbove E p.1, w.1 ∉ (Q i).spectralSystem.exceptional,
      (s (.inl i) p).eulerPolynomial = (Q i).spectralSystem.inducedEulerPolynomial p.1 h) →
    (∀ j (p : V), ∃ h : p.1 ∉ (D j).spectralSystem.exceptional,
      (s (.inr j) p).eulerPolynomial = (D j).spectralSystem.eulerPolynomial p.1 h) →
    (∀ (p : V) (h : H p), ∃ C : ℝ, ∀ z, ‖χ z p h‖ ≤ C) →
    (∀ (p : V) (h : H p), ∃ h' : H p, ∀ z, χ z p h' = starRingEnd ℂ (χ z p h)) →
    (∀ (x : X) (T' : Finset V) (h : (p : V) → H p), ∃ A B : ℂ,
      HasSum (fun i => (a i * ordinary i x) * ∏ p ∈ T', χ (.inl i) p (h p)) A ∧
      HasSum (fun j => (d j * twisted j x) * ∏ p ∈ T', χ (.inr j) p (h p)) B ∧ A = c * B) →
    Function.Injective (fun i => (U i).isoClass) →
    Function.Injective (fun j => (Ξ j).isoClass) →
    ∀ (i₀ : I) (o : Fin l → I) (a₀ : ℂ), a₀ ≠ 0 →
      (U i₀).isoClass = T.isoClass →
      (Q i₀).spectralSystem.SameEulerPolynomials P₁.spectralSystem →
      (∀ j : Fin l, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j)).isoClass ∧
        ((Q (o j)).localComponent w₁.1).IsIrreducible) →
      ∀ (hQ : ∀ j, IsAdmissible ((Q (o j)).localComponent w₁.1).representation),
      (∀ j x, a (o j) * ordinary (o j) x = a₀ *
        Character.distribution μH ((Q (o j)).localComponent w₁.1).representation (hQ j) x.1.2) →
      ∀ (hD : ∀ j, IsAdmissible (((D j).localComponent v₁).representation.comp ρ))
        (A : ∀ j, Module.End ℂ ((D j).localComponent v₁).Space),
      (∀ j, IsKappaIntertwiner κ (((D j).localComponent v₁).representation.comp ρ) (A j)) →
      (∀ j x, twisted j x =
        twistedDistribution μG (((D j).localComponent v₁).representation.comp ρ) (hD j) (A j)
          x.1.1) →
      HasCyclicInductionCuspidalHeckeComparisonAt.{uF, uE, uV, uW} w₁ hw₁ σ hr P₁ κ b e₀ μG μH

omit [Module.Finite F E] in
set_option maxHeartbeats 16000000 in
theorem cyclicInductionHeckeComparisonFromFibres
    (hw₁ : ∀ w, w = w₁) (σ : E ≃ₐ[F] E) (hr : r + 1 = (m + 1) * l)
    {T : CuspidalOperatorRealization E m} (P₁ : CuspidalSpectralPresentation.{uE, uW} T)
    (κ : Fvˣ →* Circle) (b : Module.Basis (Fin l) Fv Ew) (e₀ : Ew)
    (μG : Measure Gv) [μG.IsHaarMeasure] (μH : Measure Hw) [μH.IsHaarMeasure] :
    CyclicInductionHeckeComparisonFromFibresStatement.{uF, uE, uV, uW}
      w₁ hw₁ σ hr P₁ κ b e₀ μG μH := by
  intro hcyc θ X ρ S I J U Q Ξ D V H χ s a d ordinary twisted c hSat hUp hLow hBd hSt hCmp
    hinjU hinjΞ i₀ o a₀ ha₀ hU₀ hRef hOrb hQ hupper hD A hA htw
  have hn : r + 1 = (m + 1) * Module.finrank F E := by rw [hcyc.2.1]; exact hr
  obtain ⟨hcrit, hcof, hweak, -⟩ := cyclicInductionHeckeFibreExtraction F E r m hn S I J X
    (fun i => (Q i).spectralSystem) (fun j => (D j).spectralSystem) χ s a d ordinary twisted c
    hSat hUp hLow hBd hSt hCmp i₀
  have hconj (j : Fin l) :
      (U i₀).isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j)).isoClass := by
    rw [hU₀]
    exact (hOrb j).1
  have hmem (j : Fin l) : ∀ p : V, χ (.inl (o j)) p = χ (.inl i₀) p := by
    refine (hcrit (o j)).mpr fun p => ?_
    obtain ⟨h₀, -⟩ := hUp i₀ p
    obtain ⟨h₁, -⟩ := hUp (o j) p
    exact ⟨h₀, h₁, inducedEulerGaloisInvariance (T := U i₀) (T' := U (o j))
      (Q i₀) (Q (o j)) ((σ ^ (j : ℕ))⁻¹) (hconj j) p.1 h₀ h₁⟩
  refine ⟨I, J, V, H, fun _ => inferInstance, fun _ => inferInstance, χ, fun i x => a i * ordinary i x,
    fun j x => d j * twisted j x, c, hBd, hSt, hCmp, i₀, U, Q, Ξ, D, ?_⟩
  intro I₀ J₀
  refine ⟨fun j => ⟨o j, hmem j⟩, hQ, fun j => hD j.1, fun j => A j.1, a₀, fun j => d j.1,
    fun i i' h => Subtype.ext (hinjU h), fun j j' h => Subtype.ext (hinjΞ h), ?_, ?_, hOrb, ha₀,
    hupper, fun j x => congrArg (d j.1 * ·) (htw j.1 x)⟩
  · intro i
    filter_upwards [hcof ⟨i.1, i.2⟩, hRef.eventually_above (F := F)] with p hp hq
    obtain ⟨h₀, h, heq⟩ := hp
    refine ⟨fun w => (hq w).1, h, ?_⟩
    rw [← heq]
    exact Langlands.Unramified.SpectralSystem.inducedEulerPolynomial_congr p _ _
      fun w => ((hq w).2 (h₀ w) ((hq w).1)).symm
  · intro j
    exact ⟨(hweak ⟨j.1, j.2⟩).of_sameEulerPolynomials
      (Langlands.Unramified.SpectralSystem.sameEulerPolynomials_refl _) hRef,
      hA j.1⟩

end Local

end Langlands.TraceFormula
