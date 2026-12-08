import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel
import Langlands.TraceFormula.GeneralLinearGlobalizationTensorTrace

/-! # Spectral and geometric expansions for sums of compact tensors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke Langlands.Unramified
open Langlands.BaseChange Langlands.JacquetLanglands
open scoped CategoryTheory.MonObj CompactlySupported Classical

namespace Langlands.TraceFormula

open GlobalizationTensor CyclicInductionFactored

universe u uι

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "G" => cyclicBaseGroup F n
set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Gp" p => PlaceGroupPoints F G (.inr p)
set_option hygiene false in
local notation "U" => baseSpectralIntegralSubgroup F n
set_option hygiene false in
local notation "μ" => baseSpectralFiniteHaar F n
set_option hygiene false in
local notation "hUc" => isCompact_glIntegralSubgroup F n

private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
private local instance (p : Places) : MeasurableSpace (Gp p) := borel _
private local instance (p : Places) : BorelSpace (Gp p) := ⟨rfl⟩
private local instance (p : Places) : LocallyCompactSpace (Gp p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact (localMatrixHomeomorph F n p).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F p) n)
private local instance (p : Places) : TotallyDisconnectedSpace (Gp p) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (FiniteCompletion F p) n
  exact (localMatrixHomeomorph F n p).symm.totallyDisconnectedSpace
private local instance (p : Places) : (μ p).IsHaarMeasure := baseSpectralFiniteHaar_isHaar F n p
private local instance : MeasurableSpace (InfiniteAdelicGL F n) := borel _
private local instance : BorelSpace (InfiniteAdelicGL F n) := ⟨rfl⟩

variable (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (ν : Measure (InfiniteAdelicGL F n)) (s : Finset Places)

set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "d" => GeneralLinearGroupPoints.infiniteHomeomorph F n
set_option hygiene false in
local notation "mInf" => ν.map (d).symm
set_option hygiene false in
local notation "A" => AdelicGroupPoints F G
set_option hygiene false in
local notation "mAd" => (Measure.haar : Measure A)
set_option hygiene false in
local notation "Factors" P => RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U μ mInf mAd P
set_option hygiene false in
local notation "Tail" => {p : Places // p ∉ s}
set_option hygiene false in
local notation "tensor" => pullbackCompactAdelicTensor F n
  (GeneralLinearGroupPoints.adelicHomeomorph F n).toHomeomorph
set_option hygiene false in
local notation "unit" => fun p : Places => TestFunction.characteristic (U p).isClopen (hUc p)
set_option hygiene false in
local notation "R" => haarQuotientL2IntegratedAction F G T i hi I e hc mAd

set_option maxHeartbeats 3200000 in
/-- The ordinary geometric and cuspidal spectral expansions of a sum of
compact tensors with a common smooth archimedean kernel. -/
def GeneralLinearGlobalizationTensorSumSpectralTraceStatement : Prop :=
  ν.IsHaarMeasure →
  ∀ (D : Set (Submodule ℂ S)) [∀ Q : D, CompleteSpace Q.val]
    (C : ∀ Q : D, Factors Q.val)
    (χ : {Q : D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥} →
      (p : Tail) → SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r →ₐ[ℂ] ℂ),
    CuspidalSphericalExpansionSums F r hPD T i hi I e hc mInf mAd s D C χ →
  ∀ (a : ArchimedeanGL.SmoothCompactKernel F n) (hb : Integrable (a.val.val ∘ d) mInf)
    {Idx : Type uι} [Fintype Idx] (c : Idx → ℂ) (f : Idx → ∀ w : s, SchwartzBruhat (FiniteLocalGL F n w))
    (w v : s),
    (∀ k, HasVanishingConstantTerms (f k w : FiniteLocalGL F n w → ℂ)) →
    (∀ k g, f k v g ≠ 0 → IsRegularElliptic g) →
    let b := finiteTestSum F n c (fun k => compactFiniteGlobalizationTest F n s (f k))
    let ψ := tensor a b
    ∃ hp : Integrable ψ mAd,
      GeneralLinearSimpleTraceExpansion F n T i hi I e hc v.1 ψ hp ∧
      HasSum (fun Q : {Q : D // ∀ p : Tail, fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥} =>
        ∑ k, c k * (((C Q.1).scale : ℂ) * archimedeanFactorTrace (C := C Q.1) (hb := hb) *
          ∏ p ∈ s ∪ (C Q.1).exceptional,
            Character.distribution (μ p) ((C Q.1).ρ p) ((C Q.1).admissible p)
              (if hp : p ∈ s then baseSpectralFiniteTest F n p (f k ⟨p, hp⟩) else unit p)))
        (operatorTrace (R ψ hp))

set_option maxHeartbeats 9600000 in
theorem generalLinearGlobalizationTensorSumSpectralTrace :
    GeneralLinearGlobalizationTensorSumSpectralTraceStatement.{u,uι} F r hPD T i hi I e hc ν s := by
  classical
  intro hν D _ C χ hExp a hb Idx _ c f w v hw hv b ψ
  have hArch (Q : D) : IsTraceClass (integratedIsometricAction mInf (C Q).σ
      (C Q).archNorm (C Q).archMeas _ hb) := by
    obtain ⟨j, -, hj⟩ := (C Q).archOccurrence
    exact schemeArchimedeanTraceTransport F G hPD hG T i hi I e hc F n
      (GeneralLinearGroupPoints.adelicHomeomorph F n) d ν (C Q).σ (C Q).archNorm
      (C Q).archMeas (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite F n)
      (generalLinearCuspidalArchimedeanTraceClass F r hPD hG T i hi I e hc)
      (C Q).archIrreducible ⟨j, hj⟩ a hb
  obtain ⟨hp, htc, _, hGeo⟩ := generalLinearGlobalizationTensorSumTrace F n s c f
    hPD hG T i hi I e hc (Nat.succ_pos r) a w v hw hv
  have hGeo₀ : GeneralLinearSimpleTraceExpansion F n T i hi I e hc v.1 ψ hp := ⟨htc, hGeo⟩
  let ψk (k : Idx) : A → ℂ := fun g => test F n s (kernelTest F n a) (f k)
    (GeneralLinearGroupPoints.adelicHomeomorph F n g)
  have hFacts (k : Idx) : ∃ hk : Integrable (ψk k) mAd,
      IsTraceClass (R (ψk k) hk) ∧ ∀ x, R (ψk k) hk x ∈ S := by
    let c₁ := fun _ : Unit => (1 : ℂ)
    let f₁ := fun _ : Unit => f k
    obtain ⟨hk, htc, hRange, -⟩ := generalLinearGlobalizationTensorSumTrace F n s c₁ f₁
      hPD hG T i hi I e hc (Nat.succ_pos r) a w v (fun _ => hw k) (fun _ => hv k)
    have h₁ := pullbackCompactAdelicTensor_globalizationSum F n s c₁ f₁ a
    have h₂ : (tensor a (finiteTestSum F n c₁ (fun i => compactFiniteGlobalizationTest F n s (f₁ i))) :
        A → ℂ) = ψk k := by
      simpa only [c₁, f₁, Fintype.sum_unique, one_mul, ψk] using h₁
    have h : ∃ h : Integrable _ mAd, IsTraceClass (R _ h) ∧ ∀ x, R _ h x ∈ S := ⟨hk, htc, hRange⟩
    rw [h₂] at h
    exact h
  choose hk hktc hkcusp using hFacts
  let C₀ (k : Idx) (p : Places) := if hp : p ∈ s then baseSpectralFiniteTest F n p (f k ⟨p, hp⟩)
    else unit p
  let sph := fun p : Tail => baseSpectralSphericalTest F r p.1
  let h₁ : ∀ p : Tail, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r := fun _ => 1
  have hSum (k : Idx) : HasSum (fun Q : {Q : D // ∀ p : Tail,
      fixedVectors ((C Q).ρ p.1) (U p.1).toSubgroup ≠ ⊥} =>
      ((C Q.1).scale : ℂ) * archimedeanFactorTrace (C := C Q.1) (hb := hb) *
        ∏ p ∈ s ∪ (C Q.1).exceptional,
          Character.distribution (μ p) ((C Q.1).ρ p) ((C Q.1).admissible p) (C₀ k p))
      (operatorTrace (R (ψk k) (hk k))) := by
    let level := restrictedSphericalLevel F s (∅ : Finset Tail)
    have hLevel : level = s := by simp [level, restrictedSphericalLevel]
    let tests := restrictedSphericalFiniteTests F U hUc s sph (C₀ k) ∅ h₁
    have hPad (p : Places) : paddedSphericalTests s (C₀ k) unit sph ∅ h₁ p = C₀ k p := by
      by_cases hp : p ∈ s <;> simp [paddedSphericalTests, hp, C₀]
    have hTest : restrictedSpectralTest F level U (a.val.val ∘ d) tests = ψk k := by
      dsimp only [ψk]
      rw [baseRestrictedSpectralTest]
      funext g
      simp only [restrictedSpectralTest, level, restrictedSphericalLevel, Finset.map_empty,
        Finset.union_empty, kernelTest]
      congr 2
      let levelEquiv : ↥level ≃ ↥s := Equiv.subtypeEquivRight fun p => by rw [hLevel]
      apply Fintype.prod_equiv levelEquiv
      intro p
      have hps : p.1 ∈ s := (levelEquiv p).2
      change paddedSphericalTests s (C₀ k) unit sph ∅ h₁ p.1
        (atPlace F G (.inr p.1) g) = _
      rw [hPad]
      dsimp only [C₀]
      rw [dite_eq_left hps]
      rfl
    have hAtoms (F₀ : A → ℂ) (h : ψk k = F₀) :
        ∃ hF : Integrable F₀ mAd, IsTraceClass (R F₀ hF) ∧
          (∀ x, R F₀ hF x ∈ S) ∧ operatorTrace (R F₀ hF) = operatorTrace (R (ψk k) (hk k)) := by
      subst F₀
      exact ⟨hk k, hktc k, hkcusp k, rfl⟩
    obtain ⟨hF, htc₀, hCusp, hTr⟩ := hAtoms _ hTest.symm
    have H := hExp (a.val.val ∘ d) hb hArch (C₀ k) ∅ h₁ hF htc₀ hCusp
    refine hTr ▸ H.congr_fun fun Q => ?_
    simp only [Finset.prod_empty, mul_one]
    apply congrArg (((C Q.1).scale : ℂ) * archimedeanFactorTrace (C := C Q.1) (hb := hb) * ·)
    apply Finset.prod_congr rfl
    intro p _
    exact congrArg (Character.distribution (μ p) ((C Q.1).ρ p) ((C Q.1).admissible p)) (hPad p).symm
  have hψ : (ψ : A → ℂ) = fun g => ∑ k, c k * ψk k g :=
    pullbackCompactAdelicTensor_globalizationSum F n s c f a
  have hFull (F₀ : A → ℂ) (h : (ψ : A → ℂ) = F₀) :
      ∃ hb : Integrable F₀ mAd, operatorTrace (R F₀ hb) = operatorTrace (R ψ hp) := by
    subst F₀
    exact ⟨hp, rfl⟩
  obtain ⟨hFin, hTrace⟩ := hFull _ hψ
  have hLin := operatorTrace_integratedIsometricAction_linearCombination mAd
    (haarQuotientL2BoundedRightAction F G T i hi I e hc)
    (norm_haarQuotientL2BoundedRightAction F G T i hi I e hc)
    (haarQuotientL2Orbit_aestronglyMeasurable F G T i hi I e hc mAd) c ψk hk hktc hFin
  change operatorTrace (R (fun g => ∑ k, c k * ψk k g) hFin) =
    ∑ k, c k * operatorTrace (R (ψk k) (hk k)) at hLin
  refine ⟨hp, hGeo₀, ?_⟩
  rw [← hTrace, hLin]
  exact hasSum_sum (s := Finset.univ) fun k _ => (hSum k).mul_left (c k)

end Langlands.TraceFormula
