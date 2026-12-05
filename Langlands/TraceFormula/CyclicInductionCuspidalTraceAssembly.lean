import Langlands.TraceFormula.CyclicRegularInductionTraceIdentitySplitCentre
import Langlands.TraceFormula.SeparatedFactoredTraceComparison
import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberProof
import Langlands.Automorphic.Unramified.WeakInductionUniqueness
import Langlands.BaseChange.CyclicInductionSpectrum

/-! # Cuspidal Hecke trace assembly for cyclic induction -/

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

local instance : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
private local instance : ValuativeRel Fv := FiniteCompletion.valuativeRel v₁
private local instance : ValuativeRel Ew := FiniteCompletion.valuativeRel w₁.1
private local instance : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v₁
private local instance : IsNonarchimedeanLocalField Ew := FiniteCompletion.isNonarchimedeanLocalField w₁.1
private local instance : T2Space Gv := LocalFieldTopology.generalLinear_t2Space Fv ((m + 1) * l)
private local instance : LocallyCompactSpace Gv :=
  LocalFieldTopology.generalLinear_locallyCompactSpace Fv ((m + 1) * l)
local instance : TotallyDisconnectedSpace Gv :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv ((m + 1) * l)
private local instance : T2Space Hw := LocalFieldTopology.generalLinear_t2Space Ew (m + 1)
private local instance : LocallyCompactSpace Hw :=
  LocalFieldTopology.generalLinear_locallyCompactSpace Ew (m + 1)
local instance : TotallyDisconnectedSpace Hw :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace Ew (m + 1)
private local instance : MeasurableSpace Gv := borel _
private local instance : BorelSpace Gv := ⟨rfl⟩
private local instance : MeasurableSpace Hw := borel _
private local instance : BorelSpace Hw := ⟨rfl⟩

/-- Paired regular elliptic tests at a finite place with a single place above it. -/
abbrev CyclicInductionRegularMatchingPair
    (b : Module.Basis (Fin l) Fv Ew) (κ : Fvˣ →* Circle) (θ : Ew ≃ₐ[Fv] Ew) (e₀ : Ew)
    (μG : Measure Gv) (μH : Measure Hw) :=
  {x : SchwartzBruhat Gv × SchwartzBruhat Hw //
    (∀ g, x.1 g ≠ 0 → IsRegularElliptic g) ∧
    (∀ h, x.2 h ≠ 0 → IsRegularElliptic (restrictionEmbedding b (m + 1) h)) ∧
    AreKappaMatching b κ θ e₀ μG μH x.1 x.2}

/-- Uniform Hecke-weighted cuspidal expansions with arithmetic labels on the two fibres.
The ordinary traces of the upper orbit use one nonzero away coefficient. Each term of the
lower fibre has a fixed κ-intertwiner and a fixed away coefficient. -/
def HasCyclicInductionCuspidalHeckeComparisonAt
    (hw₁ : ∀ w, w = w₁) (σ : E ≃ₐ[F] E) (hr : r + 1 = (m + 1) * l)
    {T : CuspidalOperatorRealization E m} (P₁ : CuspidalSpectralPresentation.{uE, uW} T)
    (κ : Fvˣ →* Circle) (b : Module.Basis (Fin l) Fv Ew) (e₀ : Ew)
    (μG : Measure Gv) [μG.IsHaarMeasure] (μH : Measure Hw) [μH.IsHaarMeasure] : Prop :=
  let θ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
  let X := CyclicInductionRegularMatchingPair (m := m) w₁ b κ θ e₀ μG μH
  let ρ : Gv →* GeneralLinear (r + 1) Fv :=
    (GeneralLinear.reindex (R := Fv) (finCongr hr)).symm.toMonoidHom
  ∃ (I : Type uE) (J : Type uF) (V : Type uF) (H : V → Type uF)
    (_ : ∀ p, Semiring (H p)) (_ : ∀ p, Algebra ℂ (H p)),
  ∃ (χ : I ⊕ J → (p : V) → H p →ₐ[ℂ] ℂ)
    (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
    (∀ (p : V) (h : H p), ∃ C : ℝ, ∀ z, ‖χ z p h‖ ≤ C) ∧
    (∀ (p : V) (h : H p), ∃ h' : H p, ∀ z, χ z p h' = starRingEnd ℂ (χ z p h)) ∧
    (∀ (x : X) (S : Finset V) (h : (p : V) → H p), ∃ A B : ℂ,
      HasSum (fun i => upper i x * ∏ p ∈ S, χ (.inl i) p (h p)) A ∧
      HasSum (fun j => lower j x * ∏ p ∈ S, χ (.inr j) p (h p)) B ∧ A = c * B) ∧
  ∃ (i₀ : I) (U : I → CuspidalOperatorRealization E m)
    (Q : ∀ i, CuspidalSpectralPresentation.{uE, uW} (U i))
    (Ξ : J → CuspidalOperatorRealization F r)
    (D : ∀ j, CuspidalSpectralPresentation.{uF, uV} (Ξ j)),
    let I₀ := HeckeCharacterFiber (fun i => χ (.inl i)) (χ (.inl i₀))
    let J₀ := HeckeCharacterFiber (fun j => χ (.inr j)) (χ (.inl i₀))
    ∃ (o : Fin l → I₀)
      (hQ : ∀ j, IsAdmissible ((Q (o j).1).localComponent w₁.1).representation)
      (hD : ∀ j : J₀, IsAdmissible (((D j.1).localComponent v₁).representation.comp ρ))
      (A : ∀ j : J₀, Module.End ℂ ((D j.1).localComponent v₁).Space)
      (a : ℂ) (d : J₀ → ℂ),
      Function.Injective (fun i : I₀ => (U i.1).isoClass) ∧
      Function.Injective (fun j : J₀ => (Ξ j.1).isoClass) ∧
      (∀ i : I₀, ∀ᶠ p : FinitePlace F in Filter.cofinite,
        ∃ (h : ∀ w : FinitePlacesAbove E p, w.1 ∉ P₁.spectralSystem.exceptional)
          (h' : ∀ w : FinitePlacesAbove E p, w.1 ∉ (Q i.1).spectralSystem.exceptional),
          P₁.spectralSystem.inducedEulerPolynomial p h =
            (Q i.1).spectralSystem.inducedEulerPolynomial p h') ∧
      (∀ j : J₀, (D j.1).spectralSystem.IsArithmeticWeakInductionOf P₁.spectralSystem ∧
        IsKappaIntertwiner κ (((D j.1).localComponent v₁).representation.comp ρ) (A j)) ∧
      (∀ j : Fin l, T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (U (o j).1).isoClass ∧
        ((Q (o j).1).localComponent w₁.1).IsIrreducible) ∧
      a ≠ 0 ∧
      (∀ j x, upper (o j).1 x = a *
        Character.distribution μH ((Q (o j).1).localComponent w₁.1).representation (hQ j) x.1.2) ∧
      (∀ j : J₀, ∀ x, lower j.1 x = d j *
        twistedDistribution μG (((D j.1).localComponent v₁).representation.comp ρ)
          (hD j) (A j) x.1.1)

end Local

private theorem cyclicPowerSurjective
    {F : Type uF} {E : Type uE} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {l : ℕ} (hcyc : IsCyclicAlgebra σ l) :
    Function.Surjective (fun i : Fin l => σ ^ (i : ℕ)) := by
  classical
  let : Module.Finite F E := hcyc.1
  intro g
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp <|
    (isOfFinOrder_of_finite σ).mem_zpowers_iff_mem_range_orderOf.mp
      (hcyc.isGalois_and_zpowers.2 g)
  exact ⟨⟨i, hcyc.2.2.2.1 ▸ Finset.mem_range.mp hi⟩, he⟩

/-- Hecke separation and the two arithmetic fibre identifications give the
fixed local trace comparison with the unweighted orbit of the inducing component. -/
def CyclicInductionCuspidalTraceAssemblyStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ) (hcyc : IsCyclicAlgebra σ l),
    letI : Module.Finite F E := hcyc.1
    haveI : IsGalois F E := hcyc.isGalois_and_zpowers.1
  ∀ (v₀ : FinitePlace F) (w₀ : FinitePlacesAbove E v₀)
    (v₁ : FinitePlace F) (w₁ : FinitePlacesAbove E v₁) (hw₁ : ∀ w, w = w₁)
    (m r : ℕ) (hr : r + 1 = (m + 1) * l) (T : CuspidalOperatorRealization E m)
    (P P₁ : CuspidalSpectralPresentation.{uE, uW} T),
    (P.localComponent w₀.1).IsIrreducible →
    (∀ i : ℕ, 0 < i → i < l →
      ∃ (U : CuspidalOperatorRealization E m) (Q : CuspidalSpectralPresentation.{uE, uW} U),
        T.isoClass.IsGaloisConjugate (σ ^ i) U.isoClass ∧
        (Q.localComponent w₀.1).IsIrreducible ∧
        (Q.localComponent w₀.1).isoClass ≠ (P.localComponent w₀.1).isoClass) →
    (P₁.localComponent w₁.1).IsIrreducible →
    let : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
    let K := FiniteCompletion F v₁
    let L := FiniteCompletion E w₁.1
    let G := GeneralLinear ((m + 1) * l) K
    let H := GeneralLinear (m + 1) L
    letI : MeasurableSpace G := borel _
    letI : MeasurableSpace H := borel _
    let θ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
    (∃ (κ : Kˣ →* Circle) (b : Module.Basis (Fin l) K L) (e₀ : L),
      Continuous κ ∧
      κ.ker = LocalClassField.normSubgroup K L ∧
      e₀ ≠ 0 ∧ θ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ ∧
      ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
        HasCyclicInductionCuspidalHeckeComparisonAt.{uF, uE, uV, uW}
          w₁ hw₁ σ hr P₁ κ b e₀ μG μH) →
    HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v₁ w₁ hw₁ hr P₁

theorem cyclicInductionCuspidalTraceAssembly :
    CyclicInductionCuspidalTraceAssemblyStatement.{uF, uE, uV, uW} := by
  classical
  intro F E _ _ _ _ _ _ _ σ l hcyc
  let : Module.Finite F E := hcyc.1
  have : IsGalois F E := hcyc.isGalois_and_zpowers.1
  intro v₀ w₀ v₁ w₁ hw₁ m r hr T P P₁ hP hdistinct hP₁
  let : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
  let : ValuativeRel (FiniteCompletion E w₁.1) := FiniteCompletion.valuativeRel w₁.1
  have := FiniteCompletion.isNonarchimedeanLocalField w₁.1
  have := LocalFieldTopology.generalLinear_t2Space (FiniteCompletion E w₁.1) (m + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion E w₁.1) (m + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
    (FiniteCompletion E w₁.1) (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := borel _
  have : BorelSpace (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := ⟨rfl⟩
  dsimp only
  rintro ⟨κ, b, e₀, hκ, hker, he₀, hsign, hexp⟩
  refine ⟨κ, b, e₀, hκ, hker, he₀, hsign, ?_⟩
  intro μG _ μH _
  obtain ⟨I, J, V, H, _, _, χ, upper, lower, c, hbound, hconj, hsum, i₀, U, Q, Ξ, D,
      o, hQ, hD, A, a, d, hI, hJ, hEuler, hInd, hOrbit, ha, hUpper, hLower⟩ := hexp μG μH
  let I₀ := HeckeCharacterFiber (fun i : I => χ (.inl i)) (χ (.inl i₀))
  let J₀ := HeckeCharacterFiber (fun j : J => χ (.inr j)) (χ (.inl i₀))
  have hfree (g : E ≃ₐ[F] E) (hg : T.isoClass.IsGaloisStable g) : g = 1 := by
    obtain ⟨i, rfl⟩ := cyclicPowerSurjective hcyc g
    by_contra hn
    have hi : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun he => hn (by
      change σ ^ (i : ℕ) = 1
      rw [he, pow_zero])
    obtain ⟨U', Q', hU', hQ', hne⟩ := hdistinct i hi i.isLt
    exact P.not_isGaloisStable_of_localComponent_isoClass_ne w₀ Q' (σ ^ (i : ℕ))
      hU' hP hQ' hne hg
  have ho : Function.Bijective o := by
    constructor
    · intro j k hjk
      have hclass : IsoClass.galoisConj ((σ ^ (j : ℕ))⁻¹) T.isoClass =
          IsoClass.galoisConj ((σ ^ (k : ℕ))⁻¹) T.isoClass := by
        rw [← (IsoClass.isGaloisConjugate_iff _ _ _).mp (hOrbit j).1,
          ← (IsoClass.isGaloisConjugate_iff _ _ _).mp (hOrbit k).1, hjk]
      have hg := hfree ((σ ^ (j : ℕ)) * (σ ^ (k : ℕ))⁻¹) <|
        (IsoClass.isGaloisStable_iff _ _).mpr <| by
          rw [IsoClass.galoisConj_mul, ← hclass, ← IsoClass.galoisConj_mul,
            mul_inv_cancel, IsoClass.galoisConj_one]
      exact cyclicPowers_injective hcyc (mul_inv_eq_one.mp hg)
    · intro i
      obtain ⟨g, hg⟩ := inducedEulerCuspidalFiber F E T (U i.1) P₁ (Q i.1) (hEuler i)
      obtain ⟨j, hj⟩ := cyclicPowerSurjective hcyc g⁻¹
      change σ ^ (j : ℕ) = g⁻¹ at hj
      have hj' : (σ ^ (j : ℕ))⁻¹ = g := by rw [hj, inv_inv]
      refine ⟨j, hI ?_⟩
      exact ((IsoClass.isGaloisConjugate_iff _ _ _).mp (hOrbit j).1).trans
        (hj' ▸ ((IsoClass.isGaloisConjugate_iff _ _ _).mp hg).symm)
  let eo : Fin l ≃ I₀ := Equiv.ofBijective o ho
  have hw (j : J₀) : (Ξ j.1).isoClass.IsWeakInductionOf.{uF, uE, uV, uW} T.isoClass :=
    (IsoClass.isWeakInductionOf_isoClass_iff (Ξ j.1) T).mpr ⟨D j.1, P₁, (hInd j).1⟩
  have : Subsingleton J₀ := ⟨fun i j => hJ <|
    weakInductionUniqueness_of_cuspidalEulerConstituentRecovery
      cuspidalSpectralRigidity.2.2 F E r m _ _ _ (hw i) (hw j)⟩
  let _ := Fintype.ofFinite J₀
  let e := (Fintype.equivFin J₀).symm
  refine ⟨a, _, (fun j => Ξ (e j).1), (fun j => D (e j).1), (fun j => hD (e j)),
    (fun j => A (e j)), (fun j => c * d (e j)), ha, (fun j => ⟨hw (e j), (hInd (e j)).2⟩), ?_⟩
  intro φ f hφ hf hmatch hτ
  let θ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
  let x : CyclicInductionRegularMatchingPair (m := m) w₁ b κ θ e₀ μG μH :=
    ⟨(φ, f), hφ, hf, hmatch⟩
  have hlocal (j : Fin l) :
      Character.distribution μH ((Q (o j).1).localComponent w₁.1).representation (hQ j) f =
      Character.distribution μH
        ((P₁.localComponent w₁.1).representation.comp
          (entrywiseAut (θ ^ (j : ℕ)) (m + 1)).toMonoidHom) (hτ j) f := by
    have h := P₁.nonempty_localComponent_equiv_of_galoisConjugate w₁ (Q (o j).1) hw₁
      ((σ ^ (j : ℕ))⁻¹) (hOrbit j).1 hP₁ (hOrbit j).2
    have hθ : (uniquePlaceCompletionAutEquiv w₁ hw₁ ((σ ^ (j : ℕ))⁻¹))⁻¹ =
        θ ^ (j : ℕ) := by simp only [map_inv, inv_inv, map_pow, θ]
    rw [hθ] at h
    obtain ⟨f'⟩ := h
    exact (congrArg (fun t => t f) (Character.distribution_eq_of_equiv μH (hτ j) (hQ j) f')).symm
  have hu :
      (∑' i : I₀, upper i.1 x) = a * ∑ j : Fin l, Character.distribution μH
        ((P₁.localComponent w₁.1).representation.comp
          (entrywiseAut (θ ^ (j : ℕ)) (m + 1)).toMonoidHom) (hτ j) f := by
    calc
      (∑' i : I₀, upper i.1 x) = ∑' j : Fin l, upper (o j).1 x :=
        (eo.tsum_eq (fun i : I₀ => upper i.1 x)).symm
      _ = ∑ j : Fin l, upper (o j).1 x := tsum_fintype _
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hUpper]
        exact congrArg (a * ·) (hlocal j)
  have hcompare := boundedCharacterTraceComparison I J V H χ (fun i => upper i x)
    (fun j => lower j x) c hbound hconj (hsum x) i₀
  change (∑' i : I₀, upper i.1 x) = c * ∑' j : J₀, lower j.1 x at hcompare
  rw [hu] at hcompare
  have hl : (∑ j : Fin (Fintype.card J₀), c * lower (e j).1 x) =
      c * ∑' j : J₀, lower j.1 x := by
    rw [← Finset.mul_sum]
    exact congrArg (c * ·)
      ((tsum_fintype (fun j => lower (e j).1 x)).symm.trans (e.tsum_eq (fun j : J₀ => lower j.1 x)))
  exact (Finset.sum_congr rfl fun j _ =>
    (mul_assoc c (d (e j)) _).trans (congrArg (c * ·) (hLower (e j) x).symm)).trans
      (hl.trans hcompare.symm)

end Langlands.TraceFormula
