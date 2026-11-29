import Langlands.TraceFormula.UniformMatchedSmoothingTrace
import Langlands.TraceFormula.CyclicAdelicTensorPadding
import Langlands.TraceFormula.BoundedCharacterTraceComparison

/-! # One trace comparison scalar across the finite levels -/

noncomputable section

universe u

open MeasureTheory AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.Hecke
open scoped CompactlySupported CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open GlobalizationTensor

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 450000

private local instance acrossLevelsAffine (F : Type u) [Field F] (n₀ : ℕ) :
    IsAffine (cyclicBaseGroup F n₀).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n₀) (CommRingCat.of F)
private local instance acrossLevelsSmooth (F : Type u) [Field F] (n₀ : ℕ) :
    Smooth (cyclicBaseGroup F n₀).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n₀) (CommRingCat.of F)
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n₀ : ℕ) :
    MeasurableSpace (GeneralLinear n₀ R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n₀ : ℕ) :
    BorelSpace (GeneralLinear n₀ R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "SU[" s "]" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in
local notation "eF" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)
set_option hygiene false in
local notation "eE" => cyclicWeilAdelicHomeomorph K L r

/-- Both finite integral subgroups have mass one at all finite base places. -/
def CyclicFiniteHaarNormalization (H : CyclicLocalHaarData K L (r + 1)) : Prop :=
  ∀ v : FinitePlace K,
    H.base (.inr v) (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
      (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)) = 1 ∧
    H.upper (.inr v) (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v)) = 1

/-- Concordant finite factors with the auxiliary cusp conditions and the common elliptic place. -/
structure CyclicMatchedFiniteTests (σ : L ≃ₐ[K] L) (l : ℕ)
    (H : CyclicLocalHaarData K L (r + 1)) (s : Finset (FinitePlace K)) where
  ellipticPlace : s
  lowerCuspidalPlace : s
  upperCuspidalPlace : SU[s]
  lower : ∀ p : s, SchwartzBruhat (FiniteLocalGL K (r + 1) p)
  upper : ∀ q : SU[s], SchwartzBruhat (FiniteLocalGL L (r + 1) q)
  matching (p : s) : AreConcordant (localGalois K L σ (.inr p.1)) l
    (H.base (.inr p.1)) (H.upper (.inr p.1)) (finiteWeilLocalTensorTest K L (r + 1) s upper p) (lower p)
  lower_cuspidal : HasVanishingConstantTerms (lower lowerCuspidalPlace : FiniteLocalGL K (r + 1) lowerCuspidalPlace → ℂ)
  upper_cuspidal : HasVanishingConstantTerms (upper upperCuspidalPlace : FiniteLocalGL L (r + 1) upperCuspidalPlace → ℂ)
  lower_elliptic : IsEllipticSupported (F := ellipticPlace.1.adicCompletion K) (lower ellipticPlace)
  upper_elliptic : IsSigmaEllipticSupported (localGalois K L σ (.inr ellipticPlace.1)) l
    (finiteWeilLocalTensorTest K L (r + 1) s upper ellipticPlace)

variable {K L r}

omit [NumberField L] in
private theorem unitConcordanceOutsideLevel_mono {s t : Finset (FinitePlace K)} (hst : s ⊆ t)
    {σ : L ≃ₐ[K] L} {l : ℕ} (h : UnitConcordanceOutsideLevel K L r s σ l) :
    UnitConcordanceOutsideLevel K L r t σ l := by
  intro v hv
  exact h v (fun hvs => hv ((finite_mem_numberFieldLevelPlaces K t v).mpr
    (hst ((finite_mem_numberFieldLevelPlaces K s v).mp hvs))))

/-- Enlarge a matched finite level by integral factors. -/
def CyclicMatchedFiniteTests.pad {σ : L ≃ₐ[K] L} {l : ℕ}
    {H : CyclicLocalHaarData K L (r + 1)} {s t : Finset (FinitePlace K)}
    (P : CyclicMatchedFiniteTests K L r σ l H s) (hst : s ⊆ t)
    (hunit : UnitConcordanceOutsideLevel K L r s σ l) (hvol : CyclicFiniteHaarNormalization K L r H) :
    CyclicMatchedFiniteTests K L r σ l H t := by
  classical
  let ep : t := ⟨P.ellipticPlace.1, hst P.ellipticPlace.2⟩
  let cp : t := ⟨P.lowerCuspidalPlace.1, hst P.lowerCuspidalPlace.2⟩
  let cq : SU[t] := ⟨P.upperCuspidalPlace.1,
    numberFieldExceptionalPreimage_mono K L hst P.upperCuspidalPlace.2⟩
  refine ⟨ep, cp, cq, padFiniteTensor K (r + 1) P.lower, padFiniteTensor L (r + 1) P.upper,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p.1 ∈ s
    · rw [finiteWeilLocalTensorTest_padFiniteTensor_of_mem K L (r + 1) P.upper p hp,
        padFiniteTensor_of_mem K (r + 1) P.lower p hp]
      exact P.matching ⟨p.1, hp⟩
    · rw [finiteWeilLocalTensorTest_padFiniteTensor_of_notMem K L (r + 1) P.upper p hp,
        padFiniteTensor_of_notMem K (r + 1) P.lower p hp]
      have h := hunit p.1 (fun h => hp ((finite_mem_numberFieldLevelPlaces K s p.1).mp h))
        (H.base (.inr p.1)) (H.upper (.inr p.1)) (H.base_haar _) (H.upper_haar _)
        (hvol p.1).1 (hvol p.1).2
      exact h
  · rw [padFiniteTensor_of_mem K (r + 1) P.lower cp P.lowerCuspidalPlace.2]
    exact P.lower_cuspidal
  · rw [padFiniteTensor_of_mem L (r + 1) P.upper cq P.upperCuspidalPlace.2]
    exact P.upper_cuspidal
  · rw [padFiniteTensor_of_mem K (r + 1) P.lower ep P.ellipticPlace.2]
    exact P.lower_elliptic
  · rw [finiteWeilLocalTensorTest_padFiniteTensor_of_mem K L (r + 1) P.upper ep P.ellipticPlace.2]
    exact P.upper_elliptic

variable (K L r) (s₀ : Finset (FinitePlace K)) (σ : L ≃ₐ[K] L) (m : ℕ)
  {μF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
  (A : MatchedAdelicArchimedeanSmoothing K L (r + 1) σ m μF) (H : CyclicLocalHaarData K L (r + 1))

/-- With fixed Haar choices and archimedean smoothing data, one positive scalar compares the
traces on all finite levels containing the starting level. -/
def UniformMatchedSmoothingAcrossLevelsStatement : Prop := by
  exact GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
    IsCyclicAlgebra σ (m + 1) →
    UnitConcordanceOutsideLevel K L r s₀ σ (m + 1) → CyclicFiniteHaarNormalization K L r H →
    (∀ a : InfinitePlace K, H.base (.inl a) = μF a ∧ H.upper (.inl a) = A.μE a) →
    ∀ (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G) (hW : IsConnectedReductive W)
      (T : CommGroupScheme (Spec (CommRingCat.of K)))
      (iG : T.toGrp ⟶ G) (hiG : Function.Injective (characterRestrict iG))
      [(characterRestrict iG).range.FiniteIndex]
      (iW : T.toGrp ⟶ W) (hiW : Function.Injective (characterRestrict iW))
      [(characterRestrict iW).range.FiniteIndex]
      (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
      (hcG : IsCentral iG) (hcW : IsCentral iW)
      [(Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
      [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant],
      iW = iG ≫ AffineWeil.unit K L G → iW ≫ (unitGaloisAut K L G σ).asIso.hom = iW →
      let Θ := adelicAut K (unitGaloisAut K L G σ)
      let Γ := positiveRationalSubgroup K W T iW
      let μQ := positiveRationalQuotientHaarMeasure K W T iW
      ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
      let J := twistOperator Γ Θ hΘ μQ hΘμ
      ∃ c : ℝ, 0 < c ∧ ∀ (s : Finset (FinitePlace K)), s₀ ⊆ s →
        ∀ (k : ℕ) (P : CyclicMatchedFiniteTests K L r σ (m + 1) H s),
          let f : AdelicGroupPoints K G → ℂ := fun x =>
            test K (r + 1) s (archimedeanTensorTest K (r + 1) (A.lower (k + 1))) P.lower (eF x)
          let φ : AdelicGroupPoints K W → ℂ := fun x =>
            test L (r + 1) SU[s] (archimedeanTensorTest L (r + 1) (A.upper (k + 1))) P.upper (eE x)
          ∃ (hφ : Integrable φ Measure.haar) (hf : Integrable f Measure.haar),
            let RW := haarQuotientL2IntegratedAction K W T iW hiW I e hcW Measure.haar φ hφ
            let RG := haarQuotientL2IntegratedAction K G T iG hiG I e hcG Measure.haar f hf
            IsTraceClass RW ∧ IsTraceClass RG ∧
              (∀ x, RW x ∈ fullAEL2CuspidalSubmodule K W hPD hW T iW hiW I e hcW) ∧
              (∀ x, RG x ∈ fullAEL2CuspidalSubmodule K G hPD hG T iG hiG I e hcG) ∧
              operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem uniformMatchedSmoothingAcrossLevels :
    UniformMatchedSmoothingAcrossLevelsStatement K L r s₀ σ m A H := by
  classical
  intro hGM hTF hσ hUnit hvol hInf hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hunit hfix
    Θ Γ μQ hΘ hΘμ J
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := hW.smooth
    infer_instance
  let Levels := {s : Finset (FinitePlace K) // s₀ ⊆ s}
  let Tests := Σ s : Levels, ℕ × CyclicMatchedFiniteTests K L r σ (m + 1) H s.1
  let F (x : Tests) : AdelicGroupPoints K G → ℂ := fun g =>
    test K (r + 1) x.1.1 (archimedeanTensorTest K (r + 1) (A.lower (x.2.1 + 1))) x.2.2.lower (eF g)
  let E (x : Tests) : AdelicGroupPoints K W → ℂ := fun g =>
    test L (r + 1) SU[x.1.1] (archimedeanTensorTest L (r + 1) (A.upper (x.2.1 + 1))) x.2.2.upper (eE g)
  let R := haarQuotientL2IntegratedAction K G T iG hiG I e hcG Measure.haar
  let U := haarQuotientL2IntegratedAction K W T iW hiW I e hcW Measure.haar
  let SW := fullAEL2CuspidalSubmodule K W hPD hW T iW hiW I e hcW
  let SG := fullAEL2CuspidalSubmodule K G hPD hG T iG hiG I e hcG
  let good (c : ℝ) (x : Tests) : Prop :=
    ∃ (hE : Integrable (E x) Measure.haar) (hF : Integrable (F x) Measure.haar),
      IsTraceClass (U (E x) hE) ∧ IsTraceClass (R (F x) hF) ∧
      (∀ y, U (E x) hE y ∈ SW) ∧ (∀ y, R (F x) hF y ∈ SG) ∧
      operatorTrace (U (E x) hE ∘L J) = (c : ℂ) * operatorTrace (R (F x) hF)
  have hLevel (s : Levels) : ∃ c : ℝ, 0 < c ∧ ∀ k P, good c ⟨s, k, P⟩ := by
    have hu := unitConcordanceOutsideLevel_mono s.2 hUnit
    obtain ⟨c, hc, ht⟩ := @uniformMatchedSmoothingTrace K L _ _ _ _ _ _ r s.1 σ m μF A H
      hGM hTF hσ hu hInf hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hunit hfix hΘ hΘμ
    refine ⟨c, hc, ?_⟩
    intro k P
    exact ht P.ellipticPlace P.lowerCuspidalPlace P.upperCuspidalPlace k P.lower P.upper
      P.matching P.lower_cuspidal P.upper_cuspidal P.lower_elliptic P.upper_elliptic
  have hI (x : Tests) : ∃ c, good c x := by
    obtain ⟨c, -, hco⟩ := hLevel x.1
    exact ⟨c, hco x.2.1 x.2.2⟩
  choose d hE hF hd using hI
  let TW (x : Tests) := operatorTrace (U (E x) (hE x) ∘L J)
  let TG (x : Tests) := operatorTrace (R (F x) (hF x))
  have hmove (x : Tests) (s : Levels) (hxs : x.1.1 ⊆ s.1) (c : ℝ)
      (ht : ∀ k P, good c ⟨s, k, P⟩) : TW x = (c : ℂ) * TG x := by
    let P := x.2.2.pad hxs (unitConcordanceOutsideLevel_mono x.1.2 hUnit) hvol
    let y : Tests := ⟨s, x.2.1, P⟩
    have h1 : E y = E x := by
      funext g
      exact congrArg (fun h : C_c(AdelicGL L (r + 1), ℂ) => h (eE g))
        (globalizationTest_padFiniteTensor L (r + 1) (numberFieldExceptionalPreimage_mono K L hxs)
          (archimedeanTensorTest L (r + 1) (A.upper (x.2.1 + 1))) x.2.2.upper)
    have h2 : F y = F x := by
      funext g
      exact congrArg (fun h : C_c(AdelicGL K (r + 1), ℂ) => h (eF g))
        (globalizationTest_padFiniteTensor K (r + 1) hxs (archimedeanTensorTest K (r + 1) (A.lower (x.2.1 + 1)))
          x.2.2.lower)
    have hy := ht x.2.1 P
    change good c y at hy
    dsimp only [good] at hy
    rw [h1, h2] at hy
    obtain ⟨hE', hF', -, -, -, -, ht'⟩ := hy
    exact ht'
  have hpair (x y : Tests) : ∃ c : ℝ, 0 < c ∧ TW x = (c : ℂ) * TG x ∧ TW y = (c : ℂ) * TG y := by
    let s : Levels := ⟨x.1.1 ∪ y.1.1, x.1.2.trans Finset.subset_union_left⟩
    obtain ⟨c, hc, ht⟩ := hLevel s
    exact ⟨c, hc, hmove x s Finset.subset_union_left c ht, hmove y s Finset.subset_union_right c ht⟩
  obtain ⟨c, hc, htrace⟩ := exists_common_pos_trace_scalar TW TG hpair
  refine ⟨c, hc, fun s hs k P => ?_⟩
  let x : Tests := ⟨⟨s, hs⟩, k, P⟩
  exact ⟨hE x, hF x, (hd x).1, (hd x).2.1, (hd x).2.2.1, (hd x).2.2.2.1, htrace x⟩

end Langlands.TraceFormula
