import Langlands.TraceFormula.CalibratedAdelicTensorTrace
import Langlands.TraceFormula.SingleOrbitCuspidalSmoothingTrace

/-! # Calibration at one place using cuspidal smoothing traces -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global AdelicGroupPoints PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.JacquetLanglands
open Langlands.BaseChange Langlands.Hecke AdelicGroupAutomorphism

universe u

set_option maxRecDepth 4500
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : MeasurableSpace (FiniteAdelicGroupPoints K G) := borel _

private local instance (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : BorelSpace (FiniteAdelicGroupPoints K G) := ⟨rfl⟩

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

local instance (K : Type u) [Field K] [NumberField K] : DecidableEq (Place K) := Classical.decEq _

/-- Two pairs of isolated cuspidal smoothing traces with one proportionality
scalar transfer the distinguished local orbital equality from the first pair
to the second. The geometric tests use two archimedean convolution factors. -/
def CalibratedSingleOrbitSmoothingTraceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
  ∀ (n : ℕ) (hPD : ParabolicDynamicStatement.{u})
    (hG : IsConnectedReductive GLₙ) (hW : IsConnectedReductive Wₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (iG : T.toGrp ⟶ GLₙ) (hiG : Function.Injective (characterRestrict iG))
    [(characterRestrict iG).range.FiniteIndex]
    (iW : T.toGrp ⟶ Wₙ) (hiW : Function.Injective (characterRestrict iW))
    [(characterRestrict iW).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hcG : IsCentral iG) (hcW : IsCentral iW)
    [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant],
    let τ := unitGaloisAut K L GLₙ σ
    iW ≫ τ.asIso.hom = iW →
    let HG := normOneSubgroup K GLₙ
    let HW := normOneSubgroup K Wₙ
    let RG := rationalNormOneSubgroup K GLₙ
    let RW := rationalNormOneSubgroup K Wₙ
    let μG : Measure (AdelicGroupPoints K GLₙ) := Measure.haar
    let μW : Measure (AdelicGroupPoints K Wₙ) := Measure.haar
    let Θ := adelicAut K τ
    let θG := (normOneAut K (1 : Aut GLₙ)).toMonoidHom
    let θW := normOneAut K τ
    let Γ := positiveRationalSubgroup K Wₙ T iW
    let μQ := positiveRationalQuotientHaarMeasure K Wₙ T iW
    let SW := fullAEL2CuspidalSubmodule K Wₙ hPD hW T iW hiW I e hcW
    let Φ : AdelicGroupPoints K Wₙ → AdelicGL L n := fun g =>
      GeneralLinearGroupPoints.adelicHomeomorph L n
        (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
          (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
          (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
          (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g))
    let N : AdelicGroupPoints K Wₙ → AdelicGroupPoints K Wₙ := fun g =>
      ((List.range l).map fun k => adelicAut K (τ ^ k) g).prod
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ)
      (mInfG : Measure (InfiniteAdelicGroupPoints K GLₙ)) [mInfG.IsHaarMeasure]
      (mFinG : Measure (FiniteAdelicGroupPoints K GLₙ)) [mFinG.IsHaarMeasure]
      (hProdG : MeasurePreserving (AdelicGroupPoints.split K GLₙ).symm (mInfG.prod mFinG) μG)
      (aG : InfiniteAdelicGroupPoints K GLₙ → ℂ) (haG : Continuous aG) (hsG : HasCompactSupport aG)
      (VG : OpenSubgroup (FiniteAdelicGroupPoints K GLₙ))
      (hVG : IsCompact (VG : Set (FiniteAdelicGroupPoints K GLₙ)))
      (mInfW : Measure (InfiniteAdelicGroupPoints K Wₙ)) [mInfW.IsHaarMeasure]
      (mFinW : Measure (FiniteAdelicGroupPoints K Wₙ)) [mFinW.IsHaarMeasure]
      (hProdW : MeasurePreserving (AdelicGroupPoints.split K Wₙ).symm (mInfW.prod mFinW) μW)
      (aW : InfiniteAdelicGroupPoints K Wₙ → ℂ) (haW : Continuous aW) (hsW : HasCompactSupport aW)
      (VW : OpenSubgroup (FiniteAdelicGroupPoints K Wₙ))
      (hVW : IsCompact (VW : Set (FiniteAdelicGroupPoints K Wₙ))),
    let J := twistOperator Γ Θ hΘ μQ hΘμ
    let qG := HeckeAlgebra.normalizedIndicator mFinG VG hVG
    let qW := HeckeAlgebra.normalizedIndicator mFinW VW hVW
    let BG := adelicSmoothingAction K GLₙ mInfG mFinG μG hProdG haG hsG hPD hG T iG hiG I e hcG
    let BW := adelicSmoothingAction K Wₙ mInfW mFinW μW hProdW haW hsW hPD hW T iW hiW I e hcW
    let QW := quotientL2SmoothingAction K Wₙ mInfW mFinW μW hProdW haW hsW T iW hiW I e hcW
    let TG := BG qG 0
    let TW := BW qW 0
    IsTraceClass TG → IsTraceClass TW →
    MeasurePreserving Θ μW μW →
    (∀ x, adelicSmoothingWeight K Wₙ mInfW aW qW 0 (Θ x) =
      adelicSmoothingWeight K Wₙ mInfW aW qW 0 x) →
    ∀ (gG : Bool → HeckeAlgebra mFinG) (gW : Bool → HeckeAlgebra mFinW),
    (∀ j (x : VG) y, gG j ((x : FiniteAdelicGroupPoints K GLₙ) * y) = gG j y) →
    (∀ j (x : VG) y, gG j (y * (x : FiniteAdelicGroupPoints K GLₙ)) = gG j y) →
    (∀ j (x : VW) y, gW j ((x : FiniteAdelicGroupPoints K Wₙ) * y) = gW j y) →
    (∀ j (x : VW) y, gW j (y * (x : FiniteAdelicGroupPoints K Wₙ)) = gW j y) →
    (∀ j (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints K GLₙ),
      ∫ b, adelicSmoothingWeight K GLₙ mInfG aG (gG j) 0 (x * (b : AdelicGroupPoints K GLₙ) * y)
        ∂properParabolicHaarMeasure K GLₙ hPD hG P = 0) →
    (∀ j (P : ProperRationalParabolic Wₙ) (x y : AdelicGroupPoints K Wₙ),
      ∫ b, adelicSmoothingWeight K Wₙ mInfW aW (gW j) 0 (x * (b : AdelicGroupPoints K Wₙ) * y)
        ∂properParabolicHaarMeasure K Wₙ hPD hW P = 0) →
    let fG (j : Bool) := adelicSmoothingWeight K GLₙ mInfG aG (gG j) 1
    let fW (j : Bool) := adelicSmoothingWeight K Wₙ mInfW aW (gW j) 1
    ∀ (vEll : FinitePlace K) (wEll : FinitePlace L),
    (∀ j g, g ∈ tsupport (fG j) → IsRegularElliptic (FiniteAdelicGL.localProjection K n vEll
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n g)))) →
    (∀ j g, g ∈ tsupport (fW j) → IsRegularElliptic (FiniteAdelicGL.localProjection L n wEll
      (AdelicGL.finite L n (Φ (N g))))) →
    let ρG := normalizedPositiveHaarMeasure K GLₙ T iG hiG I e hcG
    let ρW := normalizedPositiveHaarMeasure K Wₙ T iW hiW I e hcW
    ∀ (rG : RG) (rW : RW),
    (∀ j (q : RG), (∃ x : HG,
        normOnePositiveAverage K GLₙ T iG ρG (fG j) (x⁻¹ * (q : HG) * θG x) ≠ 0) →
      IsTwistedConjugate RG θG (q : HG) (rG : HG)) →
    (∀ j (q : RW), (∃ x : HW,
        normOnePositiveAverage K Wₙ T iW ρW (fW j) (x⁻¹ * (q : HW) * θW x) ≠ 0) →
      IsTwistedConjugate RW θW (q : HW) (rW : HW)) →
    (∀ x y : twistedCentralizer θG (rG : HG), x * y = y * x) →
    (∀ x y : twistedCentralizer θW.toMonoidHom (rW : HW), x * y = y * x) →
    ∀ (v : FinitePlace K),
    let MG := PlaceGroupPoints K GLₙ (.inr v)
    let MW := PlaceGroupPoints K Wₙ (.inr v)
    let θvG := (GLₙ).affinePointsTarget (1 : Aut GLₙ).asIso.hom (placeCompletion K (.inr v))
    let θvW := (Wₙ).affinePointsTarget τ.asIso.hom (placeCompletion K (.inr v))
    let DG := normOneFinitePlaceDecomposition K GLₙ v T iG hiG I e hcG
    let DW := normOneFinitePlaceDecomposition K Wₙ v T iW hiW I e hcW
    let γv := (DG.symm (rG : HG)).1
    let δv := (DW.symm (rW : HW)).1
    let CvG := twistedCentralizer θvG γv
    let CvW := twistedCentralizer θvW δv
    ∀ [MeasurableSpace MG] [BorelSpace MG] [MeasurableSpace MW] [BorelSpace MW],
    letI := leftQuotientMeasurableSpace CvG
    letI := leftQuotientMeasurableSpace CvW
    letI := leftQuotient_borelSpace CvG
    letI := leftQuotient_borelSpace CvW
    ∀ (μvG : Measure MG) [μvG.IsHaarMeasure] (μvW : Measure MW) [μvW.IsHaarMeasure]
      (μCvG : Measure CvG) [μCvG.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μCvG]
      [μCvG.IsOpenPosMeasure] (μCvW : Measure CvW) [μCvW.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts μCvW] [μCvW.IsOpenPosMeasure]
      (νvG : Measure (LeftQuotient CvG)) (νvW : Measure (LeftQuotient CvW)),
    IsCompatible CvG μvG μCvG νvG → IsCompatible CvW μvW μCvW νvW →
    ∀ (S : Finset (Place K)), (Sum.inr v : Place K) ∈ S →
    ∀ (UG : (i : Place K) → Subgroup (PlaceGroupPoints K GLₙ i))
      (UW : (i : Place K) → Subgroup (PlaceGroupPoints K Wₙ i))
      (locG : Bool → (i : Place K) → PlaceGroupPoints K GLₙ i → ℂ)
      (locW : Bool → (i : Place K) → PlaceGroupPoints K Wₙ i → ℂ),
    (∀ j, IsAdelicFactorization K S (locG j) UG (fG j)) →
    (∀ j, IsAdelicFactorization K S (locW j) UW (fW j)) →
    (∀ i ∈ S.erase (.inr v), locG true i = locG false i) →
    (∀ i ∈ S.erase (.inr v), locW true i = locW false i) →
    ∀ (c : ℂ), c ≠ 0 →
    (∀ j, operatorTrace ((SW.orthogonalProjectionOnto ∘L (QW (gW j) 0 ∘L J) ∘L SW.subtypeL) * TW) =
      c * operatorTrace (BG (gG j) 0 * TG)) →
    operatorTrace (BG (gG false) 0 * TG) ≠ 0 →
    let OG (j : Bool) := twistedOrbitalIntegral θvG γv νvG (locG j (.inr v))
    let OW (j : Bool) := twistedOrbitalIntegral θvW δv νvW (locW j (.inr v))
    OW false = OG false → OW true = OG true

private theorem normOneAut_one_toMonoidHom (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] :
    (normOneAut K (1 : Aut G)).toMonoidHom = MonoidHom.id (normOneSubgroup K G) := by
  apply MonoidHom.ext
  intro x
  exact Subtype.ext (adelicAut_one_apply K (x : AdelicGroupPoints K G))

private theorem glNormOneAut_one (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    (normOneAut K (1 : Aut GLₙ)).toMonoidHom = MonoidHom.id (normOneSubgroup K GLₙ) :=
  normOneAut_one_toMonoidHom K GLₙ

private abbrev glWeilCalibratedTrace (K L : Type u) [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  calibratedAdelicTensorTrace K GLₙ Wₙ

private abbrev weilCuspidalCompleteSpace (K L : Type u) [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  fullAEL2Cuspidal_completeSpace K Wₙ

attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.normOneAut AdelicGroupAutomorphism.unitGaloisAut twistedCentralizer
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] AdelicGroupAutomorphism.weilGroup AffineWeil.groupScheme
  AffineWeil.unitBaseChange Corepresented.groupScheme

set_option maxHeartbeats 9000000 in
theorem calibratedSingleOrbitSmoothingTrace : CalibratedSingleOrbitSmoothingTraceStatement.{u} := by
  intro K _ _ L _ _ _ _ σ l hcyc n hPD hG hW T iG hiG hIndexG iW hiW hIndexW I hI e hcG hcW
    hHaarG hHaarW τ hFix HG HW RG RW μG μW Θ θG θW Γ μQ SW Φ N hΘ hΘμ
    mInfG hInfG mFinG hFinG hProdG aG haG hsG VG hVG
    mInfW hInfW mFinW hFinW hProdW aW haW hsW VW hVW
    J qG qW BG BW QW TG TW hTCG hTCW hΘm hInv gG gW hLeftG hRightG hLeftW hRightW
    hVanG hVanW fG fW vEll wEll hEllG hEllW ρG ρW rG rW hIsoG hIsoW hCommG hCommW v
    MG MW θvG θvW DG DW γv δv CvG CvW hMeasG hBorelG hMeasW hBorelW
    μvG hμvG μvW hμvW μCvG hRightCvG hFiniteCvG hPosCvG μCvW hRightCvW hFiniteCvW hPosCvW
    νvG νvW hνG hνW S hv UG UW locG locW hFactG hFactW hLocG hLocW c hc hTrace
    hNonzeroTrace OG OW hCal
  have : CompleteSpace SW :=
    @weilCuspidalCompleteSpace K L _ _ _ _ _ n hPD hW T iW hiW hIndexW I hI e hcW hHaarW
  let traceG (j : Bool) := operatorTrace (BG (gG j) 0 * TG)
  let traceW (j : Bool) :=
    operatorTrace ((SW.orthogonalProjectionOnto ∘L (QW (gW j) 0 ∘L J) ∘L SW.subtypeL) * TW)
  have hCalibrate := @glWeilCalibratedTrace K L _ _ _ _ _ n v T iG hiG hIndexG iW hiW hIndexW
    I hI e hcG hcW
  unfold CalibratedAdelicTensorTraceStatement at hCalibrate
  have hAtOrbits := @hCalibrate hMeasG hBorelG hMeasW hBorelW hHaarG hHaarW
    (1 : Aut GLₙ) τ (Category.comp_id iG) hFix rG rW
  dsimp only at hAtOrbits
  with_reducible
    refine @hAtOrbits hCommG hCommW μvG hμvG μvW hμvW
      μCvG hRightCvG hFiniteCvG hPosCvG μCvW hRightCvW hFiniteCvW hPosCvW νvG νvW hνG hνW S hv UG UW
      fG fW locG locW hFactG hFactW hLocG hLocW traceG traceW c hc ?_ ?_ hTrace hNonzeroTrace hCal
  · intro j
    rw [glNormOneAut_one K n]
    intro d
    have hIso := hIsoG j
    dsimp only [θG] at hIso
    rw [glNormOneAut_one K n] at hIso
    simp only [MonoidHom.id_apply] at hIso
    have hOrdinary := generalLinearSingleOrbitSmoothingTrace K n hPD hG T iG hiG I e hcG
      mInfG mFinG hProdG aG haG hsG VG hVG (gG j) (hLeftG j) (hRightG j) hTCG 0
      (hVanG j) vEll (hEllG j) rG d hIso
    rw [pow_one] at hOrdinary
    exact hOrdinary.2
  · intro j d
    have hTwisted := generalLinearSingleOrbitTwistedSmoothingTrace K L σ l hcyc n
    have hAtGroup := @hTwisted hPD hW T iW hiW hIndexW I hI e hcW hHaarW hFix
    with_reducible
      have hTerm := @hAtGroup mInfW hInfW mFinW hFinW hProdW aW haW hsW VW hVW
        (gW j) (hLeftW j) (hRightW j) hTCW hΘ hΘμ hΘm hInv 0 (hVanW j) wEll
        (hEllW j) rW d (hIsoW j)
    have hFormula := hTerm.2
    rw [pow_one] at hFormula
    with_reducible exact hFormula

end Langlands.TraceFormula
