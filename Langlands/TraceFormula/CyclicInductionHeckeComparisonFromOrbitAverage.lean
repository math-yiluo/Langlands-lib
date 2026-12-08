import Langlands.TraceFormula.CyclicInductionHeckeComparisonFromFibres
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.TraceFormula.CyclicInductionNonsplitPlaceTests

/-! # Averaging the away coefficients on a cyclic induction fibre -/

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
open Langlands.Unramified (SpectralSystem)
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

private noncomputable def averageFiniteOrbit {I : Type*} {n : ℕ} (o : Fin n → I)
    (a : I → ℂ) (i : I) : ℂ := by
  classical
  exact if i ∈ Set.range o then (∑ j, a (o j)) / (n : ℂ) else a i

private theorem hasSum_averageFiniteOrbit {I : Type*} {n : ℕ} (hn : 0 < n)
    (o : Fin n → I) (ho : Function.Injective o) (a p : I → ℂ) (p₀ z : ℂ)
    (hp : ∀ j, p (o j) = p₀) (h : HasSum (fun i => a i * p i) z) :
    HasSum (fun i => averageFiniteOrbit o a i * p i) z := by
  classical
  let d (i : I) := (averageFiniteOrbit o a i - a i) * p i
  have hSupp : Function.support d ⊆ Set.range o := by
    intro i hi
    by_contra hn
    exact hi (by simp only [d, averageFiniteOrbit, ite_eq_right hn, sub_self, zero_mul])
  have hSumFin : ∑ j, d (o j) = 0 := by
    have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [d, averageFiniteOrbit, Set.mem_range_self, ite_eq_left, hp, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [mul_div_cancel₀ _ hN, sub_self, zero_mul]
  have hFin : HasSum (fun j => d (o j)) 0 := hSumFin ▸ hasSum_fintype _
  let e := Equiv.ofInjective o ho
  have hd : HasSum d 0 := (hasSum_subtype_iff_of_support_subset hSupp).mp (e.hasSum_iff.mp hFin)
  have hAdd := h.add hd
  rw [add_zero] at hAdd
  refine hAdd.congr_fun fun i => ?_
  simp only [d, sub_mul]
  ring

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
/-- Separate the Hecke fibre using numerical systems whose Euler polynomials agree
cofinitely with the arithmetic presentations. Averaging uses the common Hecke
character of the inducing orbit at every tested place. -/
def CyclicInductionHeckeComparisonFromNumericalSpectraStatement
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
    ∀ (Pnum : I → SpectralSystem (FinitePlace E) (m + 1))
      (Dnum : J → SpectralSystem (FinitePlace F) (r + 1)),
    (∀ i, (Pnum i).SameEulerPolynomials (Q i).spectralSystem) →
    (∀ j, (Dnum j).SameEulerPolynomials (D j).spectralSystem) →
    let V := {p : FinitePlace F // p ∉ S}
    let H := fun p : V => SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
    letI : ∀ p : V, Semiring (H p) := fun _ => inferInstance
    letI : ∀ p : V, Algebra ℂ (H p) := fun _ => inferInstance
    ∀ (χ : I ⊕ J → (p : V) → H p →ₐ[ℂ] ℂ)
      (s : I ⊕ J → V → Eigenvalues (r + 1))
      (a : I → ℂ) (d : J → ℂ) (ordinary : I → X → ℂ) (twisted : J → X → ℂ) (c : ℂ),
    (∀ z (p : V), IsSatakeCharacter (CompletionPadic.padicField p.1) r (s z p) (χ z p)) →
    (∀ i (p : V), ∃ h : ∀ w : FinitePlacesAbove E p.1, w.1 ∉ (Pnum i).exceptional,
      (s (.inl i) p).eulerPolynomial = (Pnum i).inducedEulerPolynomial p.1 h) →
    (∀ j (p : V), ∃ h : p.1 ∉ (Dnum j).exceptional,
      (s (.inr j) p).eulerPolynomial = (Dnum j).eulerPolynomial p.1 h) →
    (∀ (p : V) (h : H p), ∃ C : ℝ, ∀ z, ‖χ z p h‖ ≤ C) →
    (∀ (p : V) (h : H p), ∃ h' : H p, ∀ z, χ z p h' = starRingEnd ℂ (χ z p h)) →
    (∀ (x : X) (T' : Finset V) (h : (p : V) → H p), ∃ A B : ℂ,
      HasSum (fun i => (a i * ordinary i x) * ∏ p ∈ T', χ (.inl i) p (h p)) A ∧
      HasSum (fun j => (d j * twisted j x) * ∏ p ∈ T', χ (.inr j) p (h p)) B ∧ A = c * B) →
    Function.Injective (fun i => (U i).isoClass) →
    Function.Injective (fun j => (Ξ j).isoClass) →
    ∀ (i₀ : I) (o : Fin l → I) (aOrbit : Fin l → ℂ),
      Function.Injective o → (∑ j, aOrbit j) ≠ 0 →
      (∀ j (p : V), χ (.inl (o j)) p = χ (.inl i₀) p) →
      (Q i₀).spectralSystem.SameEulerPolynomials P₁.spectralSystem →
      (∀ j : Fin l, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j)).isoClass ∧
        ((Q (o j)).localComponent w₁.1).IsIrreducible) →
      ∀ (hQ : ∀ j, IsAdmissible ((Q (o j)).localComponent w₁.1).representation),
      ∀ (characterTrace : X → ℂ),
      (∀ j x, Character.distribution μH ((Q (o j)).localComponent w₁.1).representation (hQ j) x.1.2 =
        characterTrace x) →
      (∀ j x, a (o j) * ordinary (o j) x = aOrbit j * characterTrace x) →
      ∀ (hD : ∀ j, IsAdmissible (((D j).localComponent v₁).representation.comp ρ))
        (A : ∀ j, Module.End ℂ ((D j).localComponent v₁).Space),
      (∀ j, IsKappaIntertwiner κ (((D j).localComponent v₁).representation.comp ρ) (A j)) →
      (∀ j x, twisted j x =
        twistedDistribution μG (((D j).localComponent v₁).representation.comp ρ) (hD j) (A j)
          x.1.1) →
      HasCyclicInductionCuspidalHeckeComparisonAt.{uF, uE, uV, uW} w₁ hw₁ σ hr P₁ κ b e₀ μG μH

omit [Module.Finite F E] in
set_option maxHeartbeats 16000000 in
theorem cyclicInductionHeckeComparisonFromNumericalSpectra
    (hw₁ : ∀ w, w = w₁) (σ : E ≃ₐ[F] E) (hr : r + 1 = (m + 1) * l)
    {T : CuspidalOperatorRealization E m} (P₁ : CuspidalSpectralPresentation.{uE, uW} T)
    (κ : Fvˣ →* Circle) (b : Module.Basis (Fin l) Fv Ew) (e₀ : Ew)
    (μG : Measure Gv) [μG.IsHaarMeasure] (μH : Measure Hw) [μH.IsHaarMeasure] :
    CyclicInductionHeckeComparisonFromNumericalSpectraStatement.{uF, uE, uV, uW}
      w₁ hw₁ σ hr P₁ κ b e₀ μG μH := by
  classical
  intro hcyc θ X ρ S I J U Q Ξ D Pnum Dnum hPnum hDnum V H χ s a d ordinary twisted c
    hSat hUp hLow hBd hSt hCmp hinjU hinjΞ i₀ o aOrbit ho ha hmem hRef hOrb hQ
    characterTrace hCharTrace hupper hD A hA htw
  have hn : 0 < l := Nat.pos_of_ne_zero fun hl => ha (by simp [hl])
  let a₀ := (∑ j, aOrbit j) / (l : ℂ)
  let weight (i : I) (x : X) := averageFiniteOrbit o (fun j => a j * ordinary j x) i
  have hCompare (x : X) (T' : Finset V) (h : (p : V) → H p) : ∃ A B : ℂ,
      HasSum (fun i => ((1 : ℂ) * weight i x) * ∏ p ∈ T', χ (.inl i) p (h p)) A ∧
      HasSum (fun j => (d j * twisted j x) * ∏ p ∈ T', χ (.inr j) p (h p)) B ∧ A = c * B := by
    obtain ⟨A, B, hA, hB, hEq⟩ := hCmp x T' h
    refine ⟨A, B, ?_, hB, hEq⟩
    simpa only [one_mul, weight] using hasSum_averageFiniteOrbit hn o ho
      (fun i => a i * ordinary i x) (fun i => ∏ p ∈ T', χ (.inl i) p (h p))
      (∏ p ∈ T', χ (.inl i₀) p (h p)) A
      (fun j => Finset.prod_congr rfl fun p _ => congrFun (congrArg DFunLike.coe (hmem j p)) _) hA
  have hWeight (j : Fin l) (x : X) : weight (o j) x = a₀ *
      Character.distribution μH ((Q (o j)).localComponent w₁.1).representation (hQ j) x.1.2 := by
    simp only [weight, averageFiniteOrbit, Set.mem_range_self, ite_eq_left, hupper,
      hCharTrace, a₀, ← Finset.sum_mul]
    ring
  have hRank : r + 1 = (m + 1) * Module.finrank F E := by rw [hcyc.2.1]; exact hr
  obtain ⟨_, hcof, hweak, _⟩ := cyclicInductionHeckeFibreExtraction F E r m hRank S I J X
    Pnum Dnum χ s (fun _ => 1) d weight twisted c hSat hUp hLow hBd hSt hCompare i₀
  have hPositive : (l : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨I, J, V, H, fun _ => inferInstance, fun _ => inferInstance, χ, weight,
    fun j x => d j * twisted j x, c, hBd, hSt, ?_, i₀, U, Q, Ξ, D, ?_⟩
  · intro x T' h
    simpa only [one_mul] using hCompare x T' h
  intro I₀ J₀
  refine ⟨fun j => ⟨o j, hmem j⟩, hQ, fun j => hD j.1, fun j => A j.1, a₀, fun j => d j.1,
    fun i i' h => Subtype.ext (hinjU h), fun j j' h => Subtype.ext (hinjΞ h), ?_, ?_,
    hOrb, div_ne_zero ha hPositive, hWeight, fun j x => congrArg (d j.1 * ·) (htw j.1 x)⟩
  · intro i
    have hRef' := (hPnum i₀).trans hRef
    filter_upwards [hcof ⟨i.1, i.2⟩, hRef'.eventually_above (F := F),
      (hPnum i.1).eventually_above (F := F)] with p hp h₀ hi
    obtain ⟨hP₀, hPi, heq⟩ := hp
    refine ⟨fun w => (h₀ w).1, fun w => (hi w).1, ?_⟩
    exact (SpectralSystem.inducedEulerPolynomial_congr p hP₀ _ (fun w => (h₀ w).2 _ _)).symm.trans
      (heq.trans (SpectralSystem.inducedEulerPolynomial_congr p hPi _ (fun w => (hi w).2 _ _)))
  · intro j
    exact ⟨(hweak ⟨j.1, j.2⟩).of_sameEulerPolynomials (hDnum j.1) ((hPnum i₀).trans hRef), hA j.1⟩

open Langlands.Unramified (SphericalHeckeAlgebra Eigenvalues) in
/-- The away coefficients of the inducing orbit may be averaged when the local traces on
matched tests are common on that orbit and the sum of the coefficients is nonzero. -/
def CyclicInductionHeckeComparisonFromOrbitAverageStatement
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
    ∀ (i₀ : I) (o : Fin l → I) (aOrbit : Fin l → ℂ),
      Function.Injective o → (∑ j, aOrbit j) ≠ 0 →
      (U i₀).isoClass = T.isoClass →
      (Q i₀).spectralSystem.SameEulerPolynomials P₁.spectralSystem →
      (∀ j : Fin l, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j)).isoClass ∧
        ((Q (o j)).localComponent w₁.1).IsIrreducible) →
      ∀ (hQ : ∀ j, IsAdmissible ((Q (o j)).localComponent w₁.1).representation),
      ∀ (characterTrace : X → ℂ),
      (∀ j x, Character.distribution μH ((Q (o j)).localComponent w₁.1).representation (hQ j) x.1.2 =
        characterTrace x) →
      (∀ j x, a (o j) * ordinary (o j) x = aOrbit j * characterTrace x) →
      ∀ (hD : ∀ j, IsAdmissible (((D j).localComponent v₁).representation.comp ρ))
        (A : ∀ j, Module.End ℂ ((D j).localComponent v₁).Space),
      (∀ j, IsKappaIntertwiner κ (((D j).localComponent v₁).representation.comp ρ) (A j)) →
      (∀ j x, twisted j x =
        twistedDistribution μG (((D j).localComponent v₁).representation.comp ρ) (hD j) (A j)
          x.1.1) →
      HasCyclicInductionCuspidalHeckeComparisonAt.{uF, uE, uV, uW} w₁ hw₁ σ hr P₁ κ b e₀ μG μH

omit [Module.Finite F E] in
set_option maxHeartbeats 16000000 in
theorem cyclicInductionHeckeComparisonFromOrbitAverage
    (hw₁ : ∀ w, w = w₁) (σ : E ≃ₐ[F] E) (hr : r + 1 = (m + 1) * l)
    {T : CuspidalOperatorRealization E m} (P₁ : CuspidalSpectralPresentation.{uE, uW} T)
    (κ : Fvˣ →* Circle) (b : Module.Basis (Fin l) Fv Ew) (e₀ : Ew)
    (μG : Measure Gv) [μG.IsHaarMeasure] (μH : Measure Hw) [μH.IsHaarMeasure] :
    CyclicInductionHeckeComparisonFromOrbitAverageStatement.{uF, uE, uV, uW}
      w₁ hw₁ σ hr P₁ κ b e₀ μG μH := by
  classical
  intro hcyc θ X ρ S I J U Q Ξ D V H χ s a d ordinary twisted c hSat hUp hLow hBd hSt hCmp
    hinjU hinjΞ i₀ o aOrbit ho ha hU₀ hRef hOrb hQ characterTrace hCharTrace hupper hD A hA htw
  have hmem (j : Fin l) (p : V) : χ (.inl (o j)) p = χ (.inl i₀) p := by
    have hconj : (U i₀).isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j)).isoClass := by
      rw [hU₀]
      exact (hOrb j).1
    obtain ⟨h₀, hS₀⟩ := hUp i₀ p
    obtain ⟨h₁, hS₁⟩ := hUp (o j) p
    have hEuler := inducedEulerGaloisInvariance (T := U i₀) (T' := U (o j))
      (Q i₀) (Q (o j)) ((σ ^ (j : ℕ))⁻¹) hconj p.1 h₀ h₁
    have hs : s (.inl (o j)) p = s (.inl i₀) p :=
      Langlands.Unramified.Eigenvalues.eulerPolynomial_injective (hS₁.trans (hEuler.symm.trans hS₀.symm))
    exact (hSat (.inl (o j)) p).unique (hs.symm ▸ hSat (.inl i₀) p)
  exact cyclicInductionHeckeComparisonFromNumericalSpectra w₁ hw₁ σ hr P₁ κ b e₀ μG μH hcyc
    S I J U Q Ξ D (fun i => (Q i).spectralSystem) (fun j => (D j).spectralSystem)
    (fun _ => SpectralSystem.sameEulerPolynomials_refl _) (fun _ => SpectralSystem.sameEulerPolynomials_refl _)
    χ s a d ordinary twisted c hSat hUp hLow hBd hSt hCmp hinjU hinjΞ i₀ o aOrbit ho ha hmem
    hRef hOrb hQ characterTrace hCharTrace hupper hD A hA htw

set_option maxHeartbeats 3300000 in
omit [Module.Finite F E] [CompactSpace (AdeleQuotient F)] in
/-- Every conjugate presentation has the inducing component's ordinary trace on the
regular elliptic matched pairs at the unique place. -/
theorem cyclicInduction_commonLocalTraceOnOrbit
    (hw₁ : ∀ w, w = w₁) (σ : E ≃ₐ[F] E) (hcyc : IsCyclicAlgebra σ l)
    {T U : CuspidalOperatorRealization E m}
    (P : CuspidalSpectralPresentation.{uE, uW} T) (Q : CuspidalSpectralPresentation.{uE, uW} U)
    (j : Fin l) (hQ : T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) U.isoClass)
    (hPI : (P.localComponent w₁.1).IsIrreducible) (hQI : (Q.localComponent w₁.1).IsIrreducible)
    (hPA : (P.localComponent w₁.1).IsAdmissible) (hQA : (Q.localComponent w₁.1).IsAdmissible)
    (κ : Fvˣ →* Circle) (b : Module.Basis (Fin l) Fv Ew) (e₀ : Ew)
    (hκ : Continuous κ) (hker : κ.ker = LocalClassField.normSubgroup Fv Ew) (he₀ : e₀ ≠ 0)
    (hs : uniquePlaceCompletionAutEquiv w₁ hw₁ σ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀)
    (μG : Measure Gv) [μG.IsHaarMeasure] (μH : Measure Hw) [μH.IsHaarMeasure]
    (x : CyclicInductionRegularMatchingPair (m := m) w₁ b κ
      (uniquePlaceCompletionAutEquiv w₁ hw₁ σ) e₀ μG μH) :
    Character.distribution μH (Q.localComponent w₁.1).representation hQA x.1.2 =
      Character.distribution μH (P.localComponent w₁.1).representation hPA x.1.2 := by
  let θ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap F Fv).injective
  let : IsModuleTopology Fv Ew := isModuleTopology_adicCompletion w₁
  have hLocal : IsCyclicAlgebra θ l := hcyc.2.1 ▸ isCyclicAlgebra_uniquePlace w₁ hw₁ σ
    hcyc.isGalois_and_zpowers.2
  have h := P.nonempty_localComponent_equiv_of_galoisConjugate w₁ Q hw₁
    ((σ ^ (j : ℕ))⁻¹) hQ hPI hQI
  have hθ : (uniquePlaceCompletionAutEquiv w₁ hw₁ ((σ ^ (j : ℕ))⁻¹))⁻¹ = θ ^ (j : ℕ) := by
    simp only [map_inv, inv_inv, map_pow, θ]
  rw [hθ] at h
  obtain ⟨e⟩ := h
  have hcomp := (isAdmissible_iff_of_equiv e).mpr hQA
  have hsame := cyclicInductionGaloisTraceInvariance Fv Ew θ l (m + 1) hLocal (Nat.succ_pos m)
    κ hκ hker b e₀ he₀ hs _ (P.localComponent w₁.1).representation hPI hPA
    μG μH x.1.1 x.1.2 (fun g hg => (x.2.2.1 g hg).1) x.2.2.2 j hcomp
  exact (congrArg (fun t => t x.1.2) (Character.distribution_eq_of_equiv μH hcomp hQA e)).symm.trans hsame

end Local

end Langlands.TraceFormula
