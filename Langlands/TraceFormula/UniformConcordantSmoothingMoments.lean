import Langlands.TraceFormula.AdelicConvolutionSmoothingMoments
import Langlands.TraceFormula.UniformConcordantConvolutionTrace

/-! # A uniform trace comparison for adelic smoothing moments -/

noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.BaseChange Langlands.Hecke
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

local instance smoothingIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance smoothingSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance smoothingPlaceMeasurable (K : Type u) [Field K] [NumberField K]
    (n : ℕ) (i : Place K) : MeasurableSpace (GeneralLinear n (placeCompletion K i)) := borel _

local instance smoothingPlaceBorel (K : Type u) [Field K] [NumberField K]
    (n : ℕ) (i : Place K) : BorelSpace (GeneralLinear n (placeCompletion K i)) := ⟨rfl⟩

local instance smoothingWeilPlaceMeasurable (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (i : Place K) :
    MeasurableSpace (GeneralLinear n (LocalBaseChangeAlgebra K L i)) := borel _

local instance smoothingWeilPlaceBorel (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (i : Place K) :
    BorelSpace (GeneralLinear n (LocalBaseChangeAlgebra K L i)) := ⟨rfl⟩

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ


private local instance smoothingFiniteMeasurable (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _

private local instance smoothingFiniteBorel (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smoothings with fixed trace-class level operators have a uniform ordinary and twisted
moment comparison. The local matching and elliptic support conditions are required for the
weight at index `k+1`, and the cuspidality condition for the weight at index `k`.
At `k = 0` the conclusion also gives the trace with one level operator on each side. -/
def UniformConcordantSmoothingMomentsStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  GeneralLinearBaseChangeTraceComparisonStatement.{u} →
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (n : ℕ) (hPD : ParabolicDynamicStatement.{u})
    (hG : IsConnectedReductive GLₙ) (hW : IsConnectedReductive Wₙ)
    (T₀ : CommGroupScheme (Spec (CommRingCat.of K)))
    (iG : T₀.toGrp ⟶ GLₙ) (hiG : Function.Injective (characterRestrict iG))
    [(characterRestrict iG).range.FiniteIndex]
    (iW : T₀.toGrp ⟶ Wₙ) (hiW : Function.Injective (characterRestrict iW))
    [(characterRestrict iW).range.FiniteIndex]
    (I : Type u) [Fintype I] (e₀ : T₀.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hcG : IsCentral iG) (hcW : IsCentral iW)
    [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant]
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant],
    iW = iG ≫ AffineWeil.unit K L GLₙ →
    iW ≫ (unitGaloisAut K L GLₙ σ).asIso.hom = iW →
    ∀ (S : Finset (Place K)), (∀ w : Langlands.Global.InfinitePlace K, (Sum.inl w : Place K) ∈ S) →
    ∀ (μF : (i : Place K) → Measure (GeneralLinear n (placeCompletion K i)))
      (μE : (i : Place K) → Measure (GeneralLinear n (LocalBaseChangeAlgebra K L i))),
      (∀ i ∈ S, (μF i).IsHaarMeasure ∧ (μE i).IsHaarMeasure) →
      (∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S →
        ∀ (μFv : Measure (GeneralLinear n (placeCompletion K (.inr v))))
          (μEv : Measure (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)))),
          μFv.IsHaarMeasure → μEv.IsHaarMeasure →
          μFv (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
            (show Subring (placeCompletion K (.inr v)) from
              (v.adicCompletionIntegers K).toSubring)) = 1 →
          μEv (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
            (localIntegers K L v)) = 1 →
          AreConcordant (localGalois K L σ (.inr v)) l μFv μEv
            ((Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) :
              Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)))).indicator 1)
            ((Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
              (show Subring (placeCompletion K (.inr v)) from
                (v.adicCompletionIntegers K).toSubring) :
              Set (GeneralLinear n (placeCompletion K (.inr v)))).indicator 1)) →
    let μW : Measure (AdelicGroupPoints K Wₙ) := Measure.haar
    let μG : Measure (AdelicGroupPoints K GLₙ) := Measure.haar
    let Θ := adelicAut K (unitGaloisAut K L GLₙ σ)
    let Γ := positiveRationalSubgroup K Wₙ T₀ iW
    let μQ := positiveRationalQuotientHaarMeasure K Wₙ T₀ iW
    let Φ : AdelicGroupPoints K Wₙ → AdelicGL L n := fun g =>
      GeneralLinearGroupPoints.adelicHomeomorph L n
        (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
          (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
          (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
          (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g))
    let N : AdelicGroupPoints K Wₙ → AdelicGroupPoints K Wₙ := fun g =>
      ((List.range l).map fun k => adelicAut K (unitGaloisAut K L GLₙ σ ^ k) g).prod
    let SW := fullAEL2CuspidalSubmodule K Wₙ hPD hW T₀ iW hiW I e₀ hcW
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
    ∀ (mInfW : Measure (InfiniteAdelicGroupPoints K Wₙ)) [mInfW.IsHaarMeasure]
      (mFinW : Measure (FiniteAdelicGroupPoints K Wₙ)) [mFinW.IsHaarMeasure]
      (hProdW : MeasurePreserving (AdelicGroupPoints.split K Wₙ).symm (mInfW.prod mFinW) μW)
      (aW : InfiniteAdelicGroupPoints K Wₙ → ℂ) (haW : Continuous aW) (hsW : HasCompactSupport aW)
      (KW : OpenSubgroup (FiniteAdelicGroupPoints K Wₙ))
      (hKW : IsCompact (KW : Set (FiniteAdelicGroupPoints K Wₙ)))
      (mInfG : Measure (InfiniteAdelicGroupPoints K GLₙ)) [mInfG.IsHaarMeasure]
      (mFinG : Measure (FiniteAdelicGroupPoints K GLₙ)) [mFinG.IsHaarMeasure]
      (hProdG : MeasurePreserving (AdelicGroupPoints.split K GLₙ).symm (mInfG.prod mFinG) μG)
      (aG : InfiniteAdelicGroupPoints K GLₙ → ℂ) (haG : Continuous aG) (hsG : HasCompactSupport aG)
      (KG : OpenSubgroup (FiniteAdelicGroupPoints K GLₙ))
      (hKG : IsCompact (KG : Set (FiniteAdelicGroupPoints K GLₙ))),
    let J := twistOperator Γ Θ hΘ μQ hΘμ
    let qW := HeckeAlgebra.normalizedIndicator mFinW KW hKW
    let qG := HeckeAlgebra.normalizedIndicator mFinG KG hKG
    let RW := adelicSmoothingAction K Wₙ mInfW mFinW μW hProdW haW hsW hPD hW T₀ iW hiW I e₀ hcW
    let RG := adelicSmoothingAction K GLₙ mInfG mFinG μG hProdG haG hsG hPD hG T₀ iG hiG I e₀ hcG
    let QW := quotientL2SmoothingAction K Wₙ mInfW mFinW μW hProdW haW hsW T₀ iW hiW I e₀ hcW
    let TW := RW qW 0
    let TG := RG qG 0
    IsTraceClass TW → IsTraceClass TG →
    MeasurePreserving Θ μW μW →
    (∀ a, adelicSmoothingWeight K Wₙ mInfW aW qW 0 (Θ a) =
      adelicSmoothingWeight K Wₙ mInfW aW qW 0 a) →
    ∃ c : ℝ, 0 < c ∧
    ∀ (gW : HeckeAlgebra mFinW) (gG : HeckeAlgebra mFinG),
      (∀ a : KW, ∀ x, gW ((a : FiniteAdelicGroupPoints K Wₙ) * x) = gW x) →
      (∀ a : KW, ∀ x, gW (x * (a : FiniteAdelicGroupPoints K Wₙ)) = gW x) →
      (∀ a : KG, ∀ x, gG ((a : FiniteAdelicGroupPoints K GLₙ) * x) = gG x) →
      (∀ a : KG, ∀ x, gG (x * (a : FiniteAdelicGroupPoints K GLₙ)) = gG x) →
    ∀ (k : ℕ)
      (φloc : (i : Place K) → GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
      (floc : (i : Place K) → GeneralLinear n (placeCompletion K i) → ℂ),
      (∀ i ∈ S, Continuous (φloc i) ∧ HasCompactSupport (φloc i)) →
      (∀ i ∈ S, Continuous (floc i) ∧ HasCompactSupport (floc i)) →
      (∀ i ∈ S, AreConcordant (localGalois K L σ i) l (μF i) (μE i) (φloc i) (floc i)) →
      (∀ (P : ProperRationalParabolic Wₙ) (x y : AdelicGroupPoints K Wₙ),
        ∫ a, adelicSmoothingWeight K Wₙ mInfW aW gW k (x * (a : AdelicGroupPoints K Wₙ) * y)
          ∂properParabolicHaarMeasure K Wₙ hPD hW P = 0) →
      (∀ (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints K GLₙ),
        ∫ a, adelicSmoothingWeight K GLₙ mInfG aG gG k (x * (a : AdelicGroupPoints K GLₙ) * y)
          ∂properParabolicHaarMeasure K GLₙ hPD hG P = 0) →
    let φ := adelicSmoothingWeight K Wₙ mInfW aW gW (k + 1)
    let f := adelicSmoothingWeight K GLₙ mInfG aG gG (k + 1)
    ∀ (w : Langlands.Global.FinitePlace L) (v : Langlands.Global.FinitePlace K),
      (∀ g ∈ tsupport φ, IsRegularElliptic (FiniteAdelicGL.localProjection L n w
        (AdelicGL.finite L n (Φ (N g))))) →
      (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n g)))) →
      IsAdelicFactorization K S (fun i p => φloc i (localPointsEquiv K L n i p))
        (localIntegralFamily K L n) φ →
      IsAdelicFactorization K S (fun i p => floc i (localGLEquiv K n i p))
        (glIntegralFamily K n) f →
      let AW := SW.orthogonalProjectionOnto ∘L (QW gW 0 ∘L J) ∘L SW.subtypeL
      let AG := RG gG 0
      operatorTrace (AW * TW ^ (k + 1)) = (c : ℂ) * operatorTrace (AG * TG ^ (k + 1)) ∧
        (k = 0 → operatorTrace (AW * TW) = (c : ℂ) * operatorTrace (AG * TG))

private abbrev glConvolutionMoments (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  adelicConvolutionSmoothingMoments K GLₙ

private abbrev weilConvolutionMoments (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  adelicConvolutionSmoothingMoments K Wₙ

private abbrev commute_weilSmoothing (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  commute_twistOperator_quotientL2SmoothingAction K Wₙ

private abbrev weilSmoothingCompactTest (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  adelicSmoothingCompactTest K Wₙ

private abbrev glSmoothingCompactTest (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  adelicSmoothingCompactTest K GLₙ

private abbrev weilSmoothingConvolution (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  adelicSmoothingConvolution K Wₙ

private abbrev glSmoothingConvolution (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  adelicSmoothingConvolution K GLₙ

private abbrev weilCuspidalCompleteSpace (K L : Type u) [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  fullAEL2Cuspidal_completeSpace K Wₙ

-- Compare the parameters of the adelic constructions without unfolding their implementation.
attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.normOneAut AdelicGroupAutomorphism.unitGaloisAut twistedCentralizer
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] AdelicGroupAutomorphism.weilGroup AffineWeil.groupScheme
  AffineWeil.unitBaseChange Corepresented.groupScheme


set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4500 in
theorem uniformConcordantSmoothingMoments : UniformConcordantSmoothingMomentsStatement.{u} := by
  intro hMatch hCompare K _ _ L _ _ _ _ σ l hcyc n hPD hG hW T₀ iG hiG hIndexG iW hiW hIndexW
    I hI e₀ hcG hcW hHaarW hHaarG hUnit hFix S hInf μF μE hHaar hUnits μW μG Θ Γ μQ Φ N SW
    hΘ hΘμ mInfW hInfW mFinW hFinW hProdW aW haW hsW KW hKW
    mInfG hInfG mFinG hFinG hProdG aG haG hsG KG hKG J qW qG RW RG QW TW TG
    hTCW hTCG hΘW hInv
  have hUniform := @uniformConcordantConvolutionTrace hMatch hCompare K _ _ L _ _ _ _ σ l hcyc
    n hPD hG hW T₀ iG hiG hIndexG iW hiW hIndexW I hI e₀ hcG hcW hHaarW hHaarG hUnit hFix
    S hInf μF μE hHaar hUnits hΘ hΘμ
  obtain ⟨c, hc, hUniform⟩ := hUniform
  have hComm := @commute_weilSmoothing K L _ _ _ _ _ n mInfW hInfW mFinW hFinW μW hProdW aW haW hsW
    T₀ iW hiW hIndexW I hI e₀ hcW hHaarW Θ hΘ hΘμ hΘW qW 0 hInv
  refine ⟨c, hc, ?_⟩
  intro gW gG hLeftW hRightW hLeftG hRightG k φloc floc hφloc hfloc hConcord
    hVanW hVanG φ f w v hEllW hEllG hFactorW hFactorG AW AG
  let φ₁ := @weilSmoothingCompactTest K L _ _ _ _ _ n mInfW hInfW mFinW aW haW hsW qW 0
  let φ₂ := @weilSmoothingCompactTest K L _ _ _ _ _ n mInfW hInfW mFinW aW haW hsW gW k
  let f₁ := @glSmoothingCompactTest K _ _ n mInfG hInfG mFinG aG haG hsG qG 0
  let f₂ := @glSmoothingCompactTest K _ _ n mInfG hInfG mFinG aG haG hsG gG k
  have hMomW := @weilConvolutionMoments K L _ _ _ _ _ n mInfW hInfW mFinW hFinW μW hProdW
    aW haW hsW hPD hW T₀ iW hiW hIndexW I hI e₀ hcW hHaarW KW hKW gW
  have hMomG := @glConvolutionMoments K _ _ n mInfG hInfG mFinG hFinG μG hProdG aG haG hsG
    hPD hG T₀ iG hiG hIndexG I hI e₀ hcG hHaarG KG hKG gG
  unfold AdelicConvolutionSmoothingMomentsStatement at hMomW hMomG
  with_reducible
    obtain ⟨hHSW₁, hHSW₂, hφ, _, hOpW⟩ := hMomW hLeftW hRightW hTCW k
    obtain ⟨hHSG₁, hHSG₂, hf, hOpG, _⟩ := hMomG hLeftG hRightG hTCG k
  have hConvW : convolutionIntegral μW φ₁ φ₂ = φ :=
    @weilSmoothingConvolution K L _ _ _ _ _ n mInfW hInfW mFinW aW haW hsW hFinW
      μW KW hKW gW k hProdW hLeftW
  have hConvG : convolutionIntegral μG f₁ f₂ = f :=
    @glSmoothingConvolution K _ _ n mInfG hInfG mFinG aG haG hsG hFinG
      μG KG hKG gG k hProdG hLeftG
  unfold convolutionIntegral at hConvW hConvG
  have hTraceHere := hUniform φloc floc hφloc hfloc hConcord
  with_reducible
    have hTraceW := hTraceHere φ₁ φ₂ hHSW₁ hHSW₂
  have hTraceEllW := hTraceW (by exact hVanW) w (hConvW.symm ▸ hEllW)
  with_reducible
    have hTraceG := hTraceEllW f₁ f₂ hHSG₁ hHSG₂
  obtain ⟨hφ', hf', hTrace⟩ := hTraceG (by exact hVanG) v (hConvG.symm ▸ hEllG)
    (hConvW.symm ▸ hFactorW) (hConvG.symm ▸ hFactorG)
  let : CompleteSpace SW :=
    @weilCuspidalCompleteSpace K L _ _ _ _ _ n hPD hW T₀ iW hiW hIndexW I hI e₀ hcW hHaarW
  have hMoment : operatorTrace (AW * TW ^ (k + 1)) =
      (c : ℂ) * operatorTrace (AG * TG ^ (k + 1)) := by
    dsimp only [AW, AG]
    rw [hOpW J hComm, hOpG]
    exact hTrace
  refine ⟨hMoment, fun hk => ?_⟩
  have hPowerW : TW ^ (k + 1) = TW := by rw [hk, Nat.zero_add, pow_one]
  have hPowerG : TG ^ (k + 1) = TG := by rw [hk, Nat.zero_add, pow_one]
  exact (congrArg (fun R => operatorTrace (AW * R)) hPowerW).symm.trans
    (hMoment.trans (congrArg (fun R => (c : ℂ) * operatorTrace (AG * R)) hPowerG))

end Langlands.TraceFormula
