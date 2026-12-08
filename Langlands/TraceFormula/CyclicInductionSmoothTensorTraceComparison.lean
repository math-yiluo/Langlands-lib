import Langlands.BaseChange.CyclicInductionArchimedeanKernel
import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.TraceFormula.CyclicInductionRationalData
import Langlands.TraceFormula.CyclicInductionUniformTraceFromExpansions
import Langlands.TraceFormula.GeneralLinearSmoothTensorCuspidalExpansion

/-! # Cyclic induction trace comparison for smooth grouped tensors -/

noncomputable section

universe u uι

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private local instance tensorTraceMatrixMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance tensorTraceMatrixBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) m

set_option hygiene false in
local notation "ωloc[" i "]" => ω.comp ((AdelicGroupPoints.ofPlace K Gₘₗ i).comp
  (localGLEquiv K (m * l) i).symm.toMonoidHom)

set_option hygiene false in
/-- `Res_{L/K} GL_m (𝔸_K) → GL_m(𝔸_L)`. -/
local notation "ΦH" => fun g => AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₘ) Hₘ
  (GroupScheme.GeneralLinear.baseChangeIso (Fin m) (Spec.algebraMap K L)).hom
  (AdelicGaloisUnit.weilAdelicEquiv K L GLₘ g)

section Tensor

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin l) K L) (m : ℕ)
  (hPDL : ParabolicDynamicStatement.{u}) (hPDK : ParabolicDynamicStatement.{u})
  (hH : IsConnectedReductive Hₘ)
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH))
  [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH]
  (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH) (hcH : IsCentral iH)
  [(Measure.haar : Measure (normOneSubgroup L Hₘ)).IsMulRightInvariant]
  (hG : IsConnectedReductive Gₘₗ)
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG))
  [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG]
  (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG) (hcG : IsCentral iG)
  [(Measure.haar : Measure (normOneSubgroup K Gₘₗ)).IsMulRightInvariant]
  (ω : AdelicGroupPoints K Gₘₗ →* Circle)
  (μG : (i : Place K) → Measure (GeneralLinear (m * l) (placeCompletion K i)))
  (μH : (i : Place K) → Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i)))
  (Δ : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
  (M : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG) →L[ℂ]
    Lp ℂ 2 (positiveRationalQuotientHaarMeasure K Gₘₗ TG iG))
  (s : Finset (Langlands.Global.FinitePlace K))
  (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin (m * l)) a.Completion, ℂ))
  (bL : ∀ a : Langlands.Global.InfinitePlace K,
    C_c(GeneralLinear m (LocalBaseChangeAlgebra K L (.inl a)), ℂ))
  (aK : ArchimedeanGL.SmoothCompactKernel K (m * l)) (aL : ArchimedeanGL.SmoothCompactKernel L m)
  (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (m * l) v))
  {Idx : Type uι} [Fintype Idx] (cU : Idx → ℂ)
  (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s, SchwartzBruhat (FiniteLocalGL L m w))
  (FU : ∀ v : s, SchwartzBruhat (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1))))
  (c : ℝ)

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- Smooth tensor tests with archimedean upper factors grouped by base place and finite
upper tests represented by a finite sum of tensors. They have cuspidal range and satisfy
the uniform cyclic induction trace comparison. -/
def CyclicInductionSmoothTensorTraceComparisonStatement : Prop :=
  (∀ (f : C_c(AdelicGroupPoints L Hₘ, ℂ)) (φ : C_c(AdelicGroupPoints K Gₘₗ, ℂ)),
    CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ (numberFieldLevelPlaces K s) f φ →
    CyclicInductionSimpleExpansions K L l b m TH iH hiH IH eH hcH TG iG hiG IG eG hcG f φ →
    CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG eG hcG M c f φ) →
  0 < m → 0 < l →
    (∀ x, aK.val.val x = archimedeanTensorTest K (m * l) bK x) →
    (∀ x, aL.val.val x = ∏ a, bL a (infiniteLocalGL K L m a x)) →
    (∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a) (bL a)) →
    (∀ x : ∀ v : s, GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L m s (fL k) v (x v) = ∏ v, FU v (x v)) →
    (∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v)) →
    (∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h)) →
    (∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K (m * l) v → ℂ)) →
    (∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L m w → ℂ)) →
    (∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g) →
    (∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g) →
  let φ := pullbackCompactAdelicTensor K (m * l)
    (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).toHomeomorph aK
    (compactFiniteGlobalizationTest K (m * l) s fK)
  let f := fun k => pullbackCompactAdelicTensor L m
    (GeneralLinearGroupPoints.adelicHomeomorph L m).toHomeomorph aL
    (compactFiniteGlobalizationTest L m SU (fL k))
  (∀ k, ∃ hk : Integrable (f k) (Measure.haar : Measure (AdelicGroupPoints L Hₘ)),
    IsTraceClass (haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH Measure.haar (f k) hk) ∧
    ∀ x, haarQuotientL2IntegratedAction L Hₘ TH iH hiH IH eH hcH Measure.haar (f k) hk x ∈
      fullAEL2CuspidalSubmodule L Hₘ hPDL hH TH iH hiH IH eH hcH) ∧
  (∃ hφ : Integrable φ (Measure.haar : Measure (AdelicGroupPoints K Gₘₗ)),
    IsTraceClass (haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG Measure.haar φ hφ) ∧
    ∀ x, haarQuotientL2IntegratedAction K Gₘₗ TG iG hiG IG eG hcG Measure.haar φ hφ x ∈
      fullAEL2CuspidalSubmodule K Gₘₗ hPDK hG TG iG hiG IG eG hcG) ∧
  CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG eG hcG M c
    (fun g => ∑ k, cU k * f k g) φ

set_option maxHeartbeats 4500000 in
theorem cyclicInductionSmoothTensorTraceComparison :
    CyclicInductionSmoothTensorTraceComparisonStatement K L l b m hPDL hPDK hH TH iH hiH IH eH hcH
      hG TG iG hiG IG eG hcG ω μG μH Δ M s bK bL aK aL fK cU fL FU c := by
  classical
  intro hS hm hl hAK hAL hArch hSum hFin hv₀ hcK hcL heK heL φ f
  obtain ⟨vc, hvc⟩ := hcK
  obtain ⟨wc, hwc⟩ := hcL
  obtain ⟨ve, hve⟩ := heK
  obtain ⟨we, hwe⟩ := heL
  obtain ⟨v₀, hv₀K, hv₀L⟩ := hv₀
  have hK := generalLinearSmoothTensorCuspidalExpansion K (m * l) (Nat.mul_pos hm hl) hPDK hG
    TG iG hiG IG eG hcG s aK fK vc ve hvc hve
  have hL (k : Idx) := generalLinearSmoothTensorCuspidalExpansion L m hm hPDL hH TH iH hiH IH eH hcH
    SU aL (fL k) wc we (hwc k) (hwe k)
  obtain ⟨hφ, hExpK, hRangeK⟩ := hK
  refine ⟨fun k => ?_, ⟨hφ, hExpK.1, hRangeK⟩, ?_⟩
  · obtain ⟨hf, hExpL, hRangeL⟩ := hL k
    exact ⟨hf, hExpL.1, hRangeL⟩
  let fSum : C_c(AdelicGroupPoints L Hₘ, ℂ) := ∑ k, cU k • f k
  have hfSum (g : AdelicGroupPoints L Hₘ) : fSum g = ∑ k, cU k * f k g := by
    simp [fSum, CompactlySupportedContinuousMap.sum_apply]
  have hExpSum : ∃ hf : Integrable fSum (Measure.haar : Measure (AdelicGroupPoints L Hₘ)),
      GeneralLinearSimpleTraceExpansion L m TH iH hiH IH eH hcH we.1 fSum hf := by
    let e := Fintype.equivFin Idx
    let recIndex := e.symm
    let localFull (k : Idx) (w : Langlands.Global.FinitePlace L) :
        SchwartzBruhat (FiniteLocalGL L m w) := if h : w ∈ SU then fL k ⟨w, h⟩ else 0
    let β (k : Idx) := finiteTest L m SU (localFull k)
    have hβ (k : Idx) : β k = compactFiniteGlobalizationTest L m SU (fL k) := by
      apply Subtype.ext
      ext y
      change (finiteTest L m SU (localFull k)).val y = finiteSchwartzTest L m SU (fL k) y
      rw [finiteTest_apply, finiteSchwartzTest_apply]
      congr 1
      exact Finset.prod_congr rfl fun w _ => by simp only [localFull, dite_eq_left w.2]
    let κ (k : Idx) := cU k • aL
    have hVanish (k : Idx) : HasVanishingConstantTerms
        (localFull k wc.1 : FiniteLocalGL L m wc.1 → ℂ) := by
      simpa only [localFull, dite_eq_left wc.2] using hwc k
    have hEll (k : Idx) (g : AdelicGL L m) (hg : g ∈ tsupport (adelicTestTensor L m (κ k) (β k))) :
        IsRegularElliptic (FiniteAdelicGL.localProjection L m we.1 (AdelicGL.finite L m g)) := by
      have hs := finiteComponent_mem_tsupport L m SU (localFull k) (κ k) we.1 we.2 g hg
      rw [SchwartzBruhat.tsupport_eq_support] at hs
      exact hwe k _ (by simpa only [localFull, dite_eq_left we.2, Function.mem_support] using hs)
    have hSummed := generalLinearTensorSimpleTraceFormula_of_simpleTraceFormula
      generalLinearSimpleTraceFormula generalLinearRadicalIntegralVanishing L m hPDL hH TH iH hiH IH eH hcH
      (generalLinearTensorCuspidalHilbertSchmidt_of_pos L m hm hPDL hH TH iH hiH IH eH hcH)
      (Fintype.card Idx) (κ ∘ recIndex) (β ∘ recIndex) (fun _ => wc.1)
      (fun j => finiteTest_twoBlock_vanishing L m SU (localFull (recIndex j)) wc.1 wc.2
        (hVanish (recIndex j))) we.1 (fun j => hEll (recIndex j))
    have hEq : (fSum : AdelicGroupPoints L Hₘ → ℂ) = fun g =>
        ∑ j : Fin (Fintype.card Idx), adelicTestTensor L m ((κ ∘ recIndex) j) ((β ∘ recIndex) j)
          (GeneralLinearGroupPoints.adelicHomeomorph L m g) := by
      funext g
      rw [hfSum g]
      refine Fintype.sum_equiv e _ _ fun k => ?_
      simp only [Function.comp_apply, recIndex, Equiv.symm_apply_apply, hβ, f,
        pullbackCompactAdelicTensor_apply]
      change cU k * (_ * _) = (cU k * _) * _
      exact (mul_assoc _ _ _).symm
    rw [hEq]
    exact hSummed
  obtain ⟨hf, hExpL⟩ := hExpSum
  -- The local factors of the two test functions.
  let φloc := baseMatrixTensorFactors K (m * l) s bK fK
  let floc : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ := fun i =>
    match i with
    | .inl a => bL a
    | .inr v => if h : v ∈ s then FU ⟨v, h⟩ else (localUnitSet K L m (.inr v)).indicator 1
  have hflocFin (v : s) : floc (.inr v.1) = FU v := by simp [floc, v.2]
  have hv₀S : (Sum.inr v₀.1 : Place K) ∈ numberFieldLevelPlaces K s :=
    (finite_mem_numberFieldLevelPlaces K s v₀.1).mpr v₀.2
  have hsuppG : ∀ g, φloc (.inr v₀.1) g ≠ 0 → IsRegularSemisimple g := by
    rw [show φloc (.inr v₀.1) = fK v₀ from baseMatrixTensorFactors_finite K (m * l) s bK fK v₀]
    exact hv₀K
  have hsuppH : ∀ h, floc (.inr v₀.1) h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h) := by
    rw [hflocFin v₀]
    exact hv₀L
  have hφfac : IsAdelicFactorization K (numberFieldLevelPlaces K s)
      (fun i p => φloc i (localGLEquiv K (m * l) i p)) (glIntegralFamily K (m * l)) φ := by
    have hTest : (φ : AdelicGroupPoints K Gₘₗ → ℂ) = fun g =>
        test K (m * l) s (archimedeanTensorTest K (m * l) bK) fK
          (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) := by
      funext g
      simp only [φ, pullbackCompactAdelicTensor_apply,
        adelicTestTensor_eq_globalizationTest K (m * l) s _ aK hAK fK]
      rfl
    rw [hTest]
    simpa only [φloc, baseMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply]
      using baseTensor_isAdelicFactorization K (m * l) s bK fK
  have hffac : IsAdelicFactorization K (numberFieldLevelPlaces K s)
      (fun i p => floc i (localPointsEquiv K L m i p)) (localIntegralFamily K L m)
      (fun g => fSum (ΦH g)) := by
    intro g
    let A (a : Langlands.Global.InfinitePlace K) := localPointsEquiv K L m (.inl a)
      (atPlace K Wₘ (.inl a) g)
    let X (v : s) := localPointsEquiv K L m (.inr v.1) (atPlace K Wₘ (.inr v.1) g)
    let Good : Set (AdelicGroupPoints K Wₘ) := {x | ∀ v ∉ s,
      atPlace K Wₘ (.inr v) x ∈ localIntegralFamily K L m (.inr v)}
    have hGood : {x : AdelicGroupPoints K Wₘ | ∀ i ∉ numberFieldLevelPlaces K s,
        atPlace K Wₘ i x ∈ localIntegralFamily K L m i} = Good := by
      ext x
      constructor
      · exact fun h v hv => h (.inr v) (fun hv' => hv ((finite_mem_numberFieldLevelPlaces K s v).mp hv'))
      · intro h i hi
        cases i with
        | inl a => exact (hi (infinite_mem_numberFieldLevelPlaces K s a)).elim
        | inr v => exact h v (fun hv => hi ((finite_mem_numberFieldLevelPlaces K s v).mpr hv))
    have hArchProjection (a : Langlands.Global.InfinitePlace K) :
        infiniteLocalGL K L m a (AdelicGL.infinite L m (cyclicWeilAdelicMap K L m g)) = A a := by
      apply (infiniteWeilMatrixCoordinates K L a m).injective
      funext w
      rw [infiniteWeilMatrixCoordinates_infiniteLocalGL, infiniteWeilMatrixCoordinates_apply]
      exact cyclicWeilAdelicMap_infiniteProjection K L m a w g
    have hVal (k : Idx) : f k (ΦH g) = (∏ a, bL a (A a)) * Good.indicator
        (fun x => ∏ v : s, weilFiniteTensorLocal K L m s (fL k) v (atPlace K Wₘ (.inr v.1) x)) g := by
      change adelicTestTensor L m aL (compactFiniteGlobalizationTest L m SU (fL k))
        (cyclicWeilAdelicMap K L m g) = _
      change aL.val.val (AdelicGL.infinite L m (cyclicWeilAdelicMap K L m g)) *
        finiteSchwartzTest L m SU (fL k) (AdelicGL.finite L m (cyclicWeilAdelicMap K L m g)) = _
      rw [weilFiniteGlobalizationTensor_apply, hAL]
      simp only [hArchProjection, Good]
    change fSum (ΦH g) = _
    rw [hfSum, hGood]
    simp_rw [hVal]
    by_cases h : g ∈ Good
    · simp only [Set.indicator_of_mem h]
      have hW (k : Idx) (v : s) :
          weilFiniteTensorLocal K L m s (fL k) v (atPlace K Wₘ (.inr v.1) g) =
            finiteWeilLocalTensorTest K L m s (fL k) v (X v) := by
        simpa only [X, weilMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply,
          weilTensorLocalFactors, tensorLocalFactors, dite_eq_left v.2] using
          congrFun (weilMatrixTensorFactors_finite K L m s 0 (fL k) v) (X v)
      simp_rw [hW]
      rw [numberFieldLevelPlaces, Finset.prod_disjSum, ← Finset.prod_attach s]
      simp only [floc, hflocFin]
      change ∑ k, cU k * ((∏ a, bL a (A a)) * ∏ v, finiteWeilLocalTensorTest K L m s (fL k) v (X v)) =
        (∏ a, bL a (A a)) * ∏ v ∈ s.attach, FU v (X v)
      simp only [← Finset.univ_eq_attach]
      rw [← hSum X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp only [Set.indicator_of_notMem h, mul_zero, Finset.sum_const_zero]
  have hZero : ∀ r ∈ rationalNormOneSubgroup L Hₘ, ∀ r' : GL (Fin m) L,
      GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
        AdelicGL.rational L m r' → ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
      ∀ x : normOneSubgroup L Hₘ, (∫ a, fSum
        (positivePointMap L Hₘ TH iH a * (x⁻¹ * r * x : normOneSubgroup L Hₘ))
          ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH) = 0 := by
    intro r _ r' hrr hnr x
    have hffac' : IsAdelicFactorization K (numberFieldLevelPlaces K s)
        (fun i => floc i ∘ localPointsHomeomorph K L m i) (localIntegralFamily K L m)
        (fSum ∘ weilAdelicComparison K L m) := hffac
    exact inductionAverage_zero_on_nonregular_orbit K L m hv₀S b TH iH hiH IH eH hcH TG iG hiG
      IG eG hcG hm _ fSum floc hffac' hsuppH r.val x.val r' hrr hnr
  have hφc : ∀ i ∈ numberFieldLevelPlaces K s,
      Continuous (φloc i) ∧ HasCompactSupport (φloc i) := fun i hi =>
    (baseChangeLocalTensorTest K L (m * l) s bK fK 0 0 i hi).1
  have hfc : ∀ i ∈ numberFieldLevelPlaces K s,
      Continuous (floc i) ∧ HasCompactSupport (floc i) := by
    intro i hi
    cases i with
    | inl a => exact ⟨(bL a).continuous, (bL a).hasCompactSupport⟩
    | inr v =>
      let q : s := ⟨v, (finite_mem_numberFieldLevelPlaces K s v).mp hi⟩
      rw [hflocFin q]
      exact ⟨(FU q).continuous, (FU q).hasCompactSupport⟩
  have hmatch : ∀ i ∈ numberFieldLevelPlaces K s,
      AreWeightedTransferMatching emb[i] ωloc[i] (Δ i) (μG i) (μH i) (φloc i) (floc i) := by
    intro i hi
    cases i with
    | inl a =>
      rw [show φloc (.inl a) = bK a from baseMatrixTensorFactors_infinite K (m * l) s bK fK a]
      exact hArch a
    | inr v =>
      let q : s := ⟨v, (finite_mem_numberFieldLevelPlaces K s v).mp hi⟩
      rw [show φloc (.inr v) = fK q from baseMatrixTensorFactors_finite K (m * l) s bK fK q,
        hflocFin q]
      exact hFin q
  have hResult := hS fSum φ ⟨φloc, floc, hφc, hfc, hmatch, ⟨v₀.1, hv₀S, hsuppG, hsuppH⟩,
    hφfac, hffac⟩ ⟨we.1, ve.1, hf, hφ, hExpL, hExpK, hZero⟩
  rwa [show (fSum : AdelicGroupPoints L Hₘ → ℂ) = (fun g => ∑ k, cU k * f k g) from funext hfSum]
    at hResult

end Tensor

end Langlands.TraceFormula
