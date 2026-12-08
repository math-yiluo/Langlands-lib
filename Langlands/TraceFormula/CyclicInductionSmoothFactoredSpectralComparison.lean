import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel
import Langlands.TraceFormula.CyclicInductionSmoothTensorTraceComparison

/-! # Factored spectral comparison with grouped smooth archimedean tests -/

noncomputable section

universe u uι

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified

namespace Langlands.TraceFormula

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

open CyclicInductionFactored

attribute [local instance] CyclicInductionFactored.factoredSpectralAffine
  CyclicInductionFactored.factoredSpectralSmooth CyclicInductionFactored.factoredSpectralMeasurable
  CyclicInductionFactored.factoredSpectralBorel CyclicInductionFactored.factoredSpectralLocallyCompact
  CyclicInductionFactored.factoredSpectralTotallyDisconnected
  CyclicInductionFactored.factoredSpectralHaar

section Comparison

open Langlands.JacquetLanglands

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

attribute [local instance] CyclicInductionFactored.factoredSpectralMatrixMeasurable
  CyclicInductionFactored.factoredSpectralMatrixBorel

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (m : ℕ)

set_option hygiene false in
local notation "N" => ((m + 1) * l + m + 1)
set_option hygiene false in
local notation "Hₙ" => cyclicBaseGroup L (m + 1)
set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup K N
set_option hygiene false in
local notation "G'" => cyclicBaseGroup K ((m + 1) * (l + 1))

variable (hPDL hPDK : ParabolicDynamicStatement.{u})
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₙ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG) [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant]
  (detChar : HeckeCharacter K) (hdetChar : detChar.HasFiniteOrder)
  (μG : (i : Place K) → Measure (GeneralLinear N (placeCompletion K i)))
  (μH : (i : Place K) → Measure (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i)))
  (Δ : (i : Place K) → GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i) → ℂ)
  (νK : Measure (InfiniteAdelicGL K N)) (νL : Measure (InfiniteAdelicGL L (m + 1)))
  (s : Finset (Langlands.Global.FinitePlace K)) (c : ℝ)

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in
local notation "TailK" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in
local notation "TailL" => {w : Langlands.Global.FinitePlace L // w ∉ SU}
set_option hygiene false in
local notation "dK" => GeneralLinearGroupPoints.infiniteHomeomorph K N
set_option hygiene false in
local notation "dL" => GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)
set_option hygiene false in
local notation "mInfK" => νK.map (dK).symm
set_option hygiene false in
local notation "mInfL" => νL.map (dL).symm
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in
local notation "hGK" => isConnectedReductive_generalLinear K (Fin N)
set_option hygiene false in
local notation "SL" => fullAEL2CuspidalSubmodule L Hₙ hPDL hGL TH iH hiH IH eH hcH
set_option hygiene false in
local notation "UL" => baseSpectralIntegralSubgroup L (m + 1)
set_option hygiene false in
local notation "UK" => baseSpectralIntegralSubgroup K N
set_option hygiene false in
local notation "FactorsL" P => RestrictedCuspidalTraceFactors L Hₙ hPDL hGL TH iH hiH IH eH hcH
  UL (baseSpectralFiniteHaar L (m + 1)) mInfL Measure.haar P
set_option hygiene false in
local notation "FactorsK" P => RestrictedCuspidalTraceFactors K Gₙ hPDK hGK TG iG hiG IG eG hcG
  UK (baseSpectralFiniteHaar K N) mInfK Measure.haar P
set_option hygiene false in
local notation "ωK" => (adelicUnitaryDeterminant K N detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓK" =>
  adelicUnitaryDeterminant_trivial_positiveRational K N detChar hdetChar TG iG IG eG
set_option hygiene false in
local notation "hωK" => (adelicUnitaryDeterminant K N detChar hdetChar).continuous
set_option hygiene false in
local notation "SpectraK" => GeneralLinearCharacterCuspidalSpectra K N hPDK TG iG hiG IG eG hcG ωK
  hΓK (adelicUnitaryDeterminant K N detChar hdetChar).continuous
  (adelicUnitaryDeterminant_trivial_radical K N detChar hdetChar hPDK)
set_option hygiene false in
local notation "JL" => (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K ((m + 1) * (l + 1)))
  TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "JK" => (positiveQuotientCharacterMultiplier K Gₙ TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "FixedK" D => {Q : (D).summands // (D).perm Q = Q}
set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin (l + 1)) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) (m + 1)
set_option hygiene false in
local notation "ωloc[" i "]" => MonoidHom.comp ωK ((AdelicGroupPoints.ofPlace K Gₙ i).comp
  (localGLEquiv K N i).symm.toMonoidHom)
set_option hygiene false in
local notation "unitL" => fun w => TestFunction.characteristic (UL w).isClopen
  (isCompact_glIntegralSubgroup L (m + 1) w)
set_option hygiene false in
local notation "unitK" => fun p => TestFunction.characteristic (UK p).isClopen
  (isCompact_glIntegralSubgroup K N p)

set_option maxHeartbeats 1000000 in
omit [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant]
  [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant] in
private theorem groupedUpperLevelTest_eq (T : Finset TailK)
    (B : C_c(InfiniteAdelicGL L (m + 1), ℂ))
    {Idx : Type*}
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (u : ∀ p : TailK, (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (k : Idx × (∀ p : T, (u p.1).support)) :
    (fun g => test L (m + 1) (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        B (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g)) =
      restrictedSpectralTest L
        (restrictedSphericalLevel L (numberFieldExceptionalPreimage (L := L) s)
          (tailPlacesAbove K L T))
        (baseSpectralIntegralSubgroup L (m + 1))
        ((B : InfiniteAdelicGL L (m + 1) → ℂ) ∘
          GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1))
        (restrictedSphericalFiniteTests L (baseSpectralIntegralSubgroup L (m + 1))
          (isCompact_glIntegralSubgroup L (m + 1)) (numberFieldExceptionalPreimage (L := L) s)
          (fun w : TailL => baseSpectralSphericalTest L m w.1)
          (fun w => if hw : w ∈ numberFieldExceptionalPreimage (L := L) s then
            baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩) else
            TestFunction.characteristic (baseSpectralIntegralSubgroup L (m + 1) w).isClopen
              (isCompact_glIntegralSubgroup L (m + 1) w))
          (tailPlacesAbove K L T) (tailSphericalElement K L m u k.2)) := by
  rw [baseRestrictedSpectralTest]
  have key : ∀ (s₁ s₂ : Finset (Langlands.Global.FinitePlace L)) (e : s₁ = s₂)
      (f₁ : ∀ v : s₁, SchwartzBruhat (PlaceGroupPoints L (cyclicBaseGroup L (m + 1)) (.inr v.1)))
      (f₂ : ∀ v : s₂, SchwartzBruhat (PlaceGroupPoints L (cyclicBaseGroup L (m + 1)) (.inr v.1))),
      (∀ w (h₁ : w ∈ s₁) (h₂ : w ∈ s₂), f₁ ⟨w, h₁⟩ = f₂ ⟨w, h₂⟩) →
      restrictedSpectralTest L s₁ (baseSpectralIntegralSubgroup L (m + 1))
          ((B : InfiniteAdelicGL L (m + 1) → ℂ) ∘
            GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)) f₁ =
        restrictedSpectralTest L s₂ (baseSpectralIntegralSubgroup L (m + 1))
          ((B : InfiniteAdelicGL L (m + 1) → ℂ) ∘
            GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)) f₂ := by
    rintro s₁ s₂ rfl f₁ f₂ hf
    have : f₁ = f₂ := funext fun v => hf v.1 v.2 v.2
    rw [this]
  refine key _ _ (preimage_restrictedSphericalLevel K L T) _ _ fun w h₁ h₂ => ?_
  by_cases hw : w ∈ numberFieldExceptionalPreimage (L := L) s
  · rw [levelUpperTests_of_mem K L m T fL u k ⟨w, h₁⟩ hw]
    simp only [restrictedSphericalFiniteTests, paddedSphericalTests, dite_eq_left hw]
  · have hwT : (⟨w, hw⟩ : TailL) ∈ tailPlacesAbove K L T := Finset.mem_subtype.mpr h₁
    rw [levelUpperTests_of_not_mem K L m T fL u k ⟨w, h₁⟩ hw]
    simp only [restrictedSphericalFiniteTests, paddedSphericalTests, dite_eq_right hw, ite_eq_left hwT]
    exact (baseSpectralSphericalTest_eq_baseSpectralFiniteTest L m w _).symm


set_option maxHeartbeats 8000000 in
private theorem groupedLevelTraceComparison
    (hS : (∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
    ∀ (f : C_c(AdelicGroupPoints L Hₙ, ℂ)) (φ : C_c(AdelicGroupPoints K G', ℂ)),
      CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ωK μG μH Δ
        (numberFieldLevelPlaces K s') f φ →
      CyclicInductionSimpleExpansions K L (l + 1) b (m + 1) TH iH hiH IH eH hcH
        TG iG hiG IG eG hcG f φ →
        CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH
          TG iG hiG IG eG hcG JL c f φ))
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (bL : ∀ a : Langlands.Global.InfinitePlace K,
      C_c(GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inl a)), ℂ))
    (aK : ArchimedeanGL.SmoothCompactKernel K N) (aL : ArchimedeanGL.SmoothCompactKernel L (m + 1))
    (hAK : ∀ x, aK.val.val x = archimedeanTensorTest K N bK x)
    (hAL : ∀ x, aL.val.val x = ∏ a, bL a (infiniteLocalGL K L (m + 1) a x))
    (hArch : ∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a) (bL a))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (hSum : ∀ x : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v (x v) =
        ∏ v, FU v (x v))
    (hFin : ∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v))
    (hv₀ : ∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h))
    (hcK : ∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K N v → ℂ))
    (hcL : ∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L (m + 1) w → ℂ))
    (heK : ∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g)
    (heL : ∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g)
    (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (hT : ∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
      (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
      (fun x : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
        (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))) :
    (∀ k : Idx × (∀ p : T, (u p.1).support), ∃ hk : Integrable (fun g => test L (m + 1)
        (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        ⟨ArchimedeanGL.kernelToContinuousMap L (m + 1) aL, aL.property⟩ (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
      IsTraceClass (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hk) ∧
      ∀ x, haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hk x ∈ SL) ∧
    ∃ (hF : Integrable (fun g => ∑ k : Idx × (∀ p : T, (u p.1).support),
        (cU k.1 * ∏ p, u p.1 (k.2 p).1) * test L (m + 1)
          (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
          ⟨ArchimedeanGL.kernelToContinuousMap L (m + 1) aL, aL.property⟩ (levelUpperTests K L m T fL u k)
          (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ))) (z : ℂ),
      LowerLevelPackage K N hPDK TG iG hiG IG eG hcG ωK hΓK hωK (restrictedSphericalLevel K s T)
        bK (levelLowerTests K ((m + 1) * l + m) T fK h) z ∧
      operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hF) =
        ((l + 1 : ℕ) : ℂ) * (c : ℂ) * z := by
  have hss' : s ⊆ restrictedSphericalLevel K s T := Finset.subset_union_left
  have hSU (w : Langlands.Global.FinitePlace L) (hw : w ∈ SU) :
      w ∈ numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T) := by
    rw [mem_numberFieldExceptionalPreimage] at hw ⊢
    exact hss' hw
  -- the hypotheses of the tensor trace comparison at the level `s ∪ T`
  have hFin' (v : restrictedSphericalLevel K s T) :
      AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1)) (μG (.inr v.1))
        (μH (.inr v.1)) (levelLowerTests K ((m + 1) * l + m) T fK h v)
        (levelMiddleTests K L m T FU u v) := by
    by_cases hv : v.1 ∈ s
    · rw [levelLowerTests_of_mem K _ T fK h v hv, levelMiddleTests_of_mem K L m T FU u v hv]
      exact hFin ⟨v.1, hv⟩
    · rw [levelLowerTests_of_not_mem K _ T fK h v hv,
        levelMiddleTests_coe_of_not_mem K L m T FU u v hv]
      exact hT ⟨v.1, hv⟩ (tail_mem_of_mem_level v.2 hv)
  have hv₀' : ∃ v₀ : restrictedSphericalLevel K s T,
      (∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ x, levelMiddleTests K L m T FU u v₀ x ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] x) := by
    obtain ⟨v₀, h₁, h₂⟩ := hv₀
    refine ⟨⟨v₀.1, hss' v₀.2⟩, ?_, ?_⟩
    · rw [levelLowerTests_of_mem K _ T fK h ⟨v₀.1, hss' v₀.2⟩ v₀.2]
      exact h₁
    · rw [levelMiddleTests_of_mem K L m T FU u ⟨v₀.1, hss' v₀.2⟩ v₀.2]
      exact h₂
  have hcK' : ∃ v : restrictedSphericalLevel K s T, HasVanishingConstantTerms
      (levelLowerTests K ((m + 1) * l + m) T fK h v : FiniteLocalGL K N v → ℂ) := by
    obtain ⟨v, hv⟩ := hcK
    refine ⟨⟨v.1, hss' v.2⟩, ?_⟩
    rw [levelLowerTests_of_mem K _ T fK h ⟨v.1, hss' v.2⟩ v.2]
    exact hv
  have hcL' : ∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k, HasVanishingConstantTerms
        (levelUpperTests K L m T fL u k w : FiniteLocalGL L (m + 1) w → ℂ) := by
    obtain ⟨w, hw⟩ := hcL
    refine ⟨⟨w.1, hSU w.1 w.2⟩, fun k => ?_⟩
    rw [levelUpperTests_of_mem K L m T fL u k ⟨w.1, hSU w.1 w.2⟩ w.2]
    exact hw k.1
  have heK' : ∃ v : restrictedSphericalLevel K s T,
      ∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v g ≠ 0 → IsRegularElliptic g := by
    obtain ⟨v, hv⟩ := heK
    refine ⟨⟨v.1, hss' v.2⟩, ?_⟩
    rw [levelLowerTests_of_mem K _ T fK h ⟨v.1, hss' v.2⟩ v.2]
    exact hv
  have heL' : ∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k g, levelUpperTests K L m T fL u k w g ≠ 0 → IsRegularElliptic g := by
    obtain ⟨w, hw⟩ := heL
    refine ⟨⟨w.1, hSU w.1 w.2⟩, fun k => ?_⟩
    rw [levelUpperTests_of_mem K L m T fL u k ⟨w.1, hSU w.1 w.2⟩ w.2]
    exact hw k.1
  -- the tensor trace comparison at the level `s ∪ T`
  have key := cyclicInductionSmoothTensorTraceComparison K L (l + 1) b (m + 1) hPDL hPDK hGL TH iH hiH
    IH eH hcH hGK TG iG hiG IG eG hcG ωK μG μH Δ JL (restrictedSphericalLevel K s T) bK bL aK aL
    (levelLowerTests K ((m + 1) * l + m) T fK h)
    (fun k : Idx × (∀ p : T, (u p.1).support) => cU k.1 * ∏ p, u p.1 (k.2 p).1)
    (levelUpperTests K L m T fL u) (levelMiddleTests K L m T FU u) c (hS _ hss')
    (Nat.succ_pos m) (Nat.succ_pos l) hAK hAL hArch
    (levelTensorSum K L m T cU fL FU u hSum) hFin' hv₀' hcK' hcL' heK' heL'
  have hφEq : (pullbackCompactAdelicTensor K ((m + 1) * (l + 1))
      (GeneralLinearGroupPoints.adelicHomeomorph K ((m + 1) * (l + 1))).toHomeomorph
      aK (compactFiniteGlobalizationTest K ((m + 1) * (l + 1)) (restrictedSphericalLevel K s T)
        (levelLowerTests K ((m + 1) * l + m) T fK h)) : AdelicGroupPoints K G' → ℂ) =
      fun g => test K ((m + 1) * (l + 1)) (restrictedSphericalLevel K s T)
        (archimedeanTensorTest K ((m + 1) * (l + 1)) bK)
        (levelLowerTests K ((m + 1) * l + m) T fK h)
        (GeneralLinearGroupPoints.adelicHomeomorph K ((m + 1) * (l + 1)) g) :=
    funext fun g => congrFun (adelicTestTensor_eq_globalizationTest K ((m + 1) * (l + 1))
      (restrictedSphericalLevel K s T) _ aK hAK (levelLowerTests K ((m + 1) * l + m) T fK h)) _
  have hfEq (k : Idx × (∀ p : T, (u p.1).support)) :
      (pullbackCompactAdelicTensor L (m + 1) (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1)).toHomeomorph
        aL (compactFiniteGlobalizationTest L (m + 1)
          (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
          (levelUpperTests K L m T fL u k)) : AdelicGroupPoints L Hₙ → ℂ) =
      fun g => test L (m + 1) (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        ⟨ArchimedeanGL.kernelToContinuousMap L (m + 1) aL, aL.property⟩ (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g) :=
    funext fun g => congrFun (adelicTestTensor_eq_globalizationTest L (m + 1)
      (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
      _ aL (fun _ => rfl) (levelUpperTests K L m T fL u k)) _
  simp only [hφEq, hfEq] at key
  obtain ⟨hfk, ⟨hφi, hφtc, hφcusp⟩, hF, hφ2, -, -, heq⟩ := key
  -- the lower conclusion at the rank `(m + 1) * (l + 1)` of the tensor trace comparison
  have hpkg : LowerLevelPackage K ((m + 1) * (l + 1)) hPDK TG iG hiG IG eG hcG ωK hΓK hωK
      (restrictedSphericalLevel K s T) bK (levelLowerTests K ((m + 1) * l + m) T fK h)
      (operatorTrace ((haarQuotientL2IntegratedAction K G' TG iG hiG IG eG hcG Measure.haar _
        hφ2).comp JL)) :=
    ⟨hφi, hφtc, hφcusp, rfl⟩
  exact ⟨hfk, hF, _, hpkg, heq⟩


set_option maxHeartbeats 3200000 in
private def SmoothFactoredSpectralComparison
    (lowerKernelCondition :
      (∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ)) → Prop) : Prop :=
  ∀ (DL : Set (Submodule ℂ SL)) [∀ Q : DL, CompleteSpace Q.val] (CL : ∀ Q : DL, FactorsL Q.val)
    (χL : ∀ (_ : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥})
      (w : TailL), SphericalHeckeAlgebra (CompletionPadic.padicField w.1) m →ₐ[ℂ] ℂ),
  CuspidalSphericalExpansionSums L m hPDL TH iH hiH IH eH hcH mInfL Measure.haar SU DL CL χL →
  ∀ (DK : SpectraK) [∀ Q : DK.summands, CompleteSpace Q.val] (CK : ∀ Q : FixedK DK, FactorsK Q.val.val)
    (badK : (FixedK DK) → Finset (Langlands.Global.FinitePlace K))
    (AK : ∀ (Q : FixedK DK) p, (CK Q).V p ≃ₗ[ℂ] (CK Q).V p) (cK : (FixedK DK) → ℂ)
    (χK : ∀ (_ : {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥})
      (p : TailK), SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m) →ₐ[ℂ] ℂ),
  DeterminantSphericalExpansionSums K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG mInfK Measure.haar s
    detChar hdetChar DK CK badK AK cK χK →
  (∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
    ∀ (f : C_c(AdelicGroupPoints L Hₙ, ℂ)) (φ : C_c(AdelicGroupPoints K G', ℂ)),
      CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ωK μG μH Δ
        (numberFieldLevelPlaces K s') f φ →
      CyclicInductionSimpleExpansions K L (l + 1) b (m + 1) TH iH hiH IH eH hcH
        TG iG hiG IG eG hcG f φ →
        CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH
          TG iG hiG IG eG hcG JL c f φ) →
  νK.IsHaarMeasure → νL.IsHaarMeasure →
  ∀ (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (bL : ∀ a : Langlands.Global.InfinitePlace K,
      C_c(GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inl a)), ℂ)),
  lowerKernelCondition bK →
  ∀ (aL : ArchimedeanGL.SmoothCompactKernel L (m + 1)),
    (∀ x, aL.val.val x = ∏ a, bL a (infiniteLocalGL K L (m + 1) a x)) →
    (∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a) (bL a)) →
  ∀ (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)))),
    (∀ x : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v (x v) =
        ∏ v, FU v (x v)) →
    (∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v)) →
    (∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h)) →
    (∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K N v → ℂ)) →
    (∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L (m + 1) w → ℂ)) →
    (∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g) →
    (∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g) →
  ∀ (hbK : Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK) mInfK)
    (hbL : Integrable
      (aL.val.val ∘ dL) mInfL)
    (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ),
    (∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
      (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
      (fun x : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
        (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))) →
    ∃ A B : ℂ,
      HasSum (fun Q : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥} =>
        (∑ k, cU k * (((CL Q.1).scale : ℂ) *
          archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
          ∏ w ∈ SU ∪ (CL Q.1).exceptional,
            Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((CL Q.1).ρ w)
              ((CL Q.1).admissible w)
              (if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k ⟨w, hw⟩)
                else unitL w))) *
          ∏ p ∈ T, (u p).sum fun α z => z * ∏ q, χL Q (tailPlaceAbove K L p q) (α q)) A ∧
      HasSum (fun Q : {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥} =>
        (cK Q.1 * archimedeanFactorTrace (C := CK Q.1) (hb := hbK) *
          ∏ p ∈ s ∪ badK Q.1,
            twistedDistribution (baseSpectralFiniteHaar K N p) ((CK Q.1).ρ p) ((CK Q.1).admissible p)
              (AK Q.1 p).toLinearMap
              (if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p)) *
          ∏ p ∈ T, χK Q p (h p)) B ∧
      A = ((l + 1 : ℕ) : ℂ) * (c : ℂ) * B

/-- Finite spherical insertions give summable cuspidal spectra on both sides, with the
cyclic degree times the uniform geometric scalar relating their sums. The upper archimedean
kernel is grouped by base places and the lower local tests are smooth. -/
def CyclicInductionSmoothFactoredSpectralComparisonStatement : Prop :=
  SmoothFactoredSpectralComparison.{u, uι}
    K L l b m hPDL hPDK TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c
    (fun bK => ∀ a, IsSmoothInfiniteLocalTest a (bK a))

/-- The factored spectral comparison when the lower tensor is supplied as a smooth kernel
agreeing pointwise with the product of its local factors. -/
def CyclicInductionKernelFactoredSpectralComparisonStatement : Prop :=
  SmoothFactoredSpectralComparison.{u, uι}
    K L l b m hPDL hPDK TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c
    (fun bK => ∃ aK : ArchimedeanGL.SmoothCompactKernel K N,
      ∀ g, aK.val.val g = archimedeanTensorTest K N bK g)

/-- Changing the value of a sum along an equation. -/
private theorem hasSum_of_eq {β : Type*} {f : β → ℂ} {a a' : ℂ} (hf : HasSum f a) (e : a = a') :
    HasSum f a' :=
  e ▸ hf

/-- Expanding a sum times a product over `T` of finitely supported sums into a sum over the
choices of one element of each support (`sum_prod_finsupp_expand`, with the product over `T`
written as a product over the elements of `T`). -/
private theorem sum_mul_prod_finsupp_eq {Ix τ : Type*} [Fintype Ix] [DecidableEq τ]
    {β : τ → Type*} (T : Finset τ) (u : ∀ p, β p →₀ ℂ) (c X : Ix → ℂ) (Y : ∀ p, β p → ℂ) :
    (∑ k, c k * X k) * ∏ p ∈ T, (u p).sum (fun a z => z * Y p a) =
      ∑ k : Ix × (∀ p : T, (u p.1).support),
        (c k.1 * ∏ p, u p.1 (k.2 p).1) * (X k.1 * ∏ p : T, Y p.1 (k.2 p).1) := by
  rw [← Finset.prod_coe_sort T]
  exact (sum_prod_finsupp_expand T u c X (fun p a => Y p.1 a)).symm

set_option maxHeartbeats 1000000 in
/-- The expansion of the determinant-twisted cuspidal trace of the lower tensor test at the
enlarged level `s ∪ T`. -/
private theorem lowerExpansionAtLevel
    (DK : SpectraK) [∀ Q : DK.summands, CompleteSpace Q.val]
    (CK : ∀ Q : FixedK DK, FactorsK Q.val.val)
    (badK : (FixedK DK) → Finset (Langlands.Global.FinitePlace K))
    (AK : ∀ (Q : FixedK DK) p, (CK Q).V p ≃ₗ[ℂ] (CK Q).V p) (cK : (FixedK DK) → ℂ)
    (χK : ∀ (_ : {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥})
      (p : TailK), SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m) →ₐ[ℂ] ℂ)
    (hKexp : DeterminantSphericalExpansionSums K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG mInfK
      Measure.haar s detChar hdetChar DK CK badK AK cK χK)
    (hνK : νK.IsHaarMeasure)
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (aK : ArchimedeanGL.SmoothCompactKernel K N)
    (haK : ∀ g, aK.val.val g = archimedeanTensorTest K N bK g)
    (hbK : Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK) mInfK)
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (z : ℂ)
    (hpkg : LowerLevelPackage K N hPDK TG iG hiG IG eG hcG ωK hΓK hωK
      (restrictedSphericalLevel K s T) bK (levelLowerTests K ((m + 1) * l + m) T fK h) z) :
    HasSum (fun Q : {Q : FixedK DK // ∀ p : TailK,
        fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥} =>
        (cK Q.1 * archimedeanFactorTrace (C := CK Q.1) (hb := hbK) *
          ∏ p ∈ s ∪ badK Q.1,
            twistedDistribution (baseSpectralFiniteHaar K N p) ((CK Q.1).ρ p) ((CK Q.1).admissible p)
              (AK Q.1 p).toLinearMap
              (if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p)) *
          ∏ p ∈ T, χK Q p (h p)) z := by
  have hpkg' := lowerLevelPackage_restricted K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG ωK hΓK
    hωK T bK fK h z hpkg
  obtain ⟨hφN, htcN, hcuspN, htrN⟩ := hpkg'
  have hArchK (Q : FixedK DK) : IsTraceClass (integratedIsometricAction mInfK (CK Q).σ
      (CK Q).archNorm (CK Q).archMeas _ hbK) := by
    have hocc := (CK Q).archOccurrence
    obtain ⟨j, -, hj⟩ := hocc
    have hker : (aK.val.val ∘ dK : InfiniteAdelicGroupPoints K Gₙ → ℂ) =
        (archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK :=
      funext fun g => haK (dK g)
    have hb := hker.symm ▸ hbK
    have htc := schemeArchimedeanTraceTransport K Gₙ hPDK hGK TG iG hiG IG eG hcG K N
      (GeneralLinearGroupPoints.adelicHomeomorph K N) dK νK (CK Q).σ (CK Q).archNorm
      (CK Q).archMeas (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite K N)
      (generalLinearCuspidalArchimedeanTraceClass K ((m + 1) * l + m) hPDK hGK TG iG hiG IG eG
        hcG) (CK Q).archIrreducible ⟨j, hj⟩ aK hb
    simpa only [hker] using htc
  have hLower := hasSum_of_eq (hKexp _ hbK hArchK
    (fun p => if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p) T h
    hφN htcN hcuspN) htrN
  refine hLower.congr_fun fun Q => ?_
  have hpadK (p : Langlands.Global.FinitePlace K) :
      paddedSphericalTests s (fun p => if hp : p ∈ s then
          baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p)
        unitK (fun p : TailK => baseSpectralSphericalTest K ((m + 1) * l + m) p.1) ∅
        (fun _ => 1) p =
      if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p := by
    by_cases hp : p ∈ s <;> simp [paddedSphericalTests, hp]
  simp only [hpadK]

set_option maxHeartbeats 1000000 in
/-- The expansions of the ordinary cuspidal traces of the upper tensor tests at the places above
the enlarged level `s ∪ T`, combined with the coefficients of the grouped upper test. -/
theorem upperKernelExpansionAtLevel
    (DL : Set (Submodule ℂ SL)) [∀ Q : DL, CompleteSpace Q.val] (CL : ∀ Q : DL, FactorsL Q.val)
    (χL : ∀ (_ : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥})
      (w : TailL), SphericalHeckeAlgebra (CompletionPadic.padicField w.1) m →ₐ[ℂ] ℂ)
    (hLexp : CuspidalSphericalExpansionSums L m hPDL TH iH hiH IH eH hcH mInfL Measure.haar SU DL
      CL χL)
    (hνL : νL.IsHaarMeasure)
    (aL : ArchimedeanGL.SmoothCompactKernel L (m + 1))
    (hbL : Integrable
      (aL.val.val ∘ dL) mInfL)
    {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (T : Finset TailK)
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (hk : ∀ k : Idx × (∀ p : T, (u p.1).support), Integrable (fun g => test L (m + 1)
        (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        ⟨ArchimedeanGL.kernelToContinuousMap L (m + 1) aL, aL.property⟩ (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ)))
    (hktc : ∀ k, IsTraceClass
      (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ (hk k)))
    (hkcusp : ∀ k x,
      haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ (hk k) x ∈ SL) :
    HasSum (fun Q : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥} =>
        (∑ k, cU k * (((CL Q.1).scale : ℂ) *
          archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
          ∏ w ∈ SU ∪ (CL Q.1).exceptional,
            Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((CL Q.1).ρ w)
              ((CL Q.1).admissible w)
              (if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k ⟨w, hw⟩)
                else unitL w))) *
          ∏ p ∈ T, (u p).sum fun α z => z * ∏ q, χL Q (tailPlaceAbove K L p q) (α q))
      (∑ k : Idx × (∀ p : T, (u p.1).support), (cU k.1 * ∏ p, u p.1 (k.2 p).1) *
        operatorTrace
          (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ (hk k))) := by
  have hArchL (Q : DL) : IsTraceClass (integratedIsometricAction mInfL (CL Q).σ
      (CL Q).archNorm (CL Q).archMeas _ hbL) := by
    have hocc := (CL Q).archOccurrence
    obtain ⟨j, -, hj⟩ := hocc
    exact schemeArchimedeanTraceTransport L Hₙ hPDL hGL TH iH hiH IH eH hcH L (m + 1)
      (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1)) dL νL (CL Q).σ (CL Q).archNorm
      (CL Q).archMeas (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite L (m + 1))
      (generalLinearCuspidalArchimedeanTraceClass L m hPDL hGL TH iH hiH IH eH hcH)
      (CL Q).archIrreducible ⟨j, hj⟩ aL hbL
  have hLsum (k : Idx × (∀ p : T, (u p.1).support)) :
      HasSum (fun Q : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥} =>
        (((CL Q.1).scale : ℂ) * archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
          ∏ w ∈ SU ∪ (CL Q.1).exceptional,
            Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((CL Q.1).ρ w)
              ((CL Q.1).admissible w)
              (paddedSphericalTests SU (fun w => if hw : w ∈ SU then
                  baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩) else unitL w)
                unitL (fun w : TailL => baseSpectralSphericalTest L m w.1) ∅ (fun _ => 1) w)) *
          ∏ w ∈ tailPlacesAbove K L T, χL Q w (tailSphericalElement K L m u k.2 w))
        (operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _
          (hk k))) := by
    have hUpperFacts : ∀ F : AdelicGroupPoints L Hₙ → ℂ,
        (fun g => test L (m + 1)
          (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
          ⟨ArchimedeanGL.kernelToContinuousMap L (m + 1) aL, aL.property⟩ (levelUpperTests K L m T fL u k)
          (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g)) = F →
        ∃ hF' : Integrable F (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
          IsTraceClass
            (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar F hF') ∧
          (∀ x, haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar F hF' x ∈
            SL) ∧
          operatorTrace
              (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar F hF') =
            operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _
              (hk k)) := by
      rintro F rfl
      exact ⟨hk k, hktc k, hkcusp k, rfl⟩
    have hFacts := hUpperFacts _ (groupedUpperLevelTest_eq K L m s T _ fL u k)
    obtain ⟨hF', htc, hcusp, htr⟩ := hFacts
    exact hasSum_of_eq (hLexp _ hbL hArchL
        (fun w => if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩)
          else unitL w)
        (tailPlacesAbove K L T) (tailSphericalElement K L m u k.2) hF' htc hcusp) htr
  refine (hasSum_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hLsum k).mul_left (cU k.1 * ∏ p, u p.1 (k.2 p).1)).congr_fun fun Q => ?_
  have hpad (k₁ : Idx) (w : Langlands.Global.FinitePlace L) :
      paddedSphericalTests SU (fun w => if hw : w ∈ SU then
          baseSpectralFiniteTest L (m + 1) w (fL k₁ ⟨w, hw⟩) else unitL w)
        unitL (fun w : TailL => baseSpectralSphericalTest L m w.1) ∅ (fun _ => 1) w =
      if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k₁ ⟨w, hw⟩) else unitL w := by
    by_cases hw : w ∈ SU <;> simp [paddedSphericalTests, hw]
  have hY (k : Idx × (∀ p : T, (u p.1).support)) :
      ∏ w ∈ tailPlacesAbove K L T, χL Q w (tailSphericalElement K L m u k.2 w) =
        ∏ p : T, ∏ q : FinitePlacesAbove L p.1.1,
          χL Q (tailPlaceAbove K L p.1 q) ((k.2 p).1 q) := by
    rw [prod_tailPlacesAbove K L T]
    exact Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => by
      rw [tailSphericalElement_tailPlaceAbove K L m u k.2 p q]
  simp only [hpad, hY]
  exact sum_mul_prod_finsupp_eq T u cU _ _

set_option maxHeartbeats 1000000 in
theorem cyclicInductionKernelFactoredSpectralComparison :
    CyclicInductionKernelFactoredSpectralComparisonStatement.{u, uι} K L l b m hPDL hPDK TH iH hiH IH eH hcH TG iG
      hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c := by
  intro DL _ CL χL hLexp DK _ CK badK AK cK χK hKexp hS hνK hνL bK bL hAK aL
    hAL hArch fK Idx _ cU fL FU hSum hFin hv₀ hcK hcL heK heL hbK hbL T h u hT
  obtain ⟨aK, haK⟩ := hAK
  have key := groupedLevelTraceComparison K L l b m hPDL hPDK TH iH hiH IH eH hcH
    TG iG hiG IG eG hcG detChar hdetChar μG μH Δ s c hS bK bL aK aL haK
    hAL hArch fK cU fL FU hSum hFin hv₀ hcK hcL heK heL T h u hT
  obtain ⟨hfk, hF, z, hpkg, heq⟩ := key
  choose hk hktc hkcusp using hfk
  have hlin := operatorTrace_integratedIsometricAction_linearCombination Measure.haar
    (haarQuotientL2BoundedRightAction L Hₙ TH iH hiH IH eH hcH)
    (norm_haarQuotientL2BoundedRightAction L Hₙ TH iH hiH IH eH hcH)
    (haarQuotientL2Orbit_aestronglyMeasurable L Hₙ TH iH hiH IH eH hcH Measure.haar)
    (fun k : Idx × (∀ p : T, (u p.1).support) => cU k.1 * ∏ p, u p.1 (k.2 p).1) _ hk hktc hF
  refine ⟨_, z, upperKernelExpansionAtLevel (hLexp := hLexp) (hνL := hνL) (aL := aL) (hbL := hbL)
      (cU := cU) (fL := fL) (u := u) (hk := hk) (hktc := hktc) (hkcusp := hkcusp),
    lowerExpansionAtLevel (hKexp := hKexp) (hνK := hνK) (aK := aK) (haK := haK) (hbK := hbK) (fK := fK)
      (h := h) (hpkg := hpkg), ?_⟩
  exact hlin.symm.trans heq

theorem cyclicInductionSmoothFactoredSpectralComparison :
    CyclicInductionSmoothFactoredSpectralComparisonStatement.{u, uι} K L l b m hPDL hPDK TH iH hiH IH eH hcH TG iG
      hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c := by
  intro DL _ CL χL hLexp DK _ CK badK AK cK χK hKexp hS hνK hνL bK bL hbKs
  exact cyclicInductionKernelFactoredSpectralComparison.{u, uι} K L l b m hPDL hPDK TH iH hiH IH eH hcH
    TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c DL CL χL hLexp DK CK badK AK cK χK
    hKexp hS hνK hνL bK bL ⟨archimedeanSmoothTensor bK hbKs, fun _ => rfl⟩

end Comparison

end Langlands.TraceFormula
