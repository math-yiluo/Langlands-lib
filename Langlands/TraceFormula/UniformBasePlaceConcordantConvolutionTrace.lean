import Langlands.TraceFormula.UniformPlaceInstances
import Langlands.Analysis.ConvolutionIntegral
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingStatement
import Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonStatement
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.Global.AdelicFunctoriality.LocalDegree


/-! # Uniform trace comparison with elliptic support at a base place -/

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

section CuspidalCompression

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hPD : ParabolicDynamicStatement.{u})
  (hG : IsConnectedReductive G)
  (Z : CommGroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

local notation "A" => AdelicGroupPoints F G
local notation "m" => (Measure.haar : Measure A)
local notation "H" => Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G Z i)
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG Z i hi I e hc
local notation "R" => haarQuotientL2IntegratedAction F G Z i hi I e hc m

set_option backward.isDefEq.respectTransparency false in
private theorem convolution_cuspidalRange
    (f₁ f₂ : C_c(A, ℂ)) (hf : Integrable (convolutionIntegral m f₁ f₂) m)
    (hvanish : ∀ (P : ProperRationalParabolic G) (x y : A),
      ∫ n, f₂ (x * (n : A) * y) ∂properParabolicHaarMeasure F G hPD hG P = 0) :
    ∀ x : H, R (convolutionIntegral m f₁ f₂) hf x ∈ S := by
  have hf₁ : Integrable f₁ m := f₁.continuous.integrable_of_hasCompactSupport f₁.hasCompactSupport
  have hf₂ : Integrable f₂ m := f₂.continuous.integrable_of_hasCompactSupport f₂.hasCompactSupport
  obtain ⟨h, hconv⟩ := integratedActionConvolution A H m
    (haarQuotientL2BoundedRightAction F G Z i hi I e hc)
    (norm_haarQuotientL2BoundedRightAction F G Z i hi I e hc)
    (haarQuotientL2Orbit_aestronglyMeasurable F G Z i hi I e hc m) f₁ f₂ hf₁ hf₂
  change R (convolutionIntegral m f₁ f₂) hf = R f₁ hf₁ ∘L R f₂ hf₂ at hconv
  intro x
  rw [hconv, ContinuousLinearMap.comp_apply]
  exact haarQuotientL2IntegratedAction_mem_fullAEL2CuspidalSubmodule F G hPD hG Z i hi I e hc
    m f₁ hf₁ _ (groupSchemeCuspidalImage F G hPD hG Z i hi I e hc f₂ hf₂ hvanish x)

end CuspidalCompression

attribute [local instance] uniformIsAffine uniformSmooth uniformPlaceMeasurable uniformPlaceBorel uniformWeilPlaceMeasurable uniformWeilPlaceBorel

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under global matching and the simple trace comparison, one positive constant
compares the traces of factorizable convolutions with locally concordant factors and
σ-elliptic and regular elliptic support at the same finite place of the base field. -/
def UniformBasePlaceConcordantConvolutionTraceStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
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
    let SW := fullAEL2CuspidalSubmodule K Wₙ hPD hW T₀ iW hiW I e₀ hcW
    let SG := fullAEL2CuspidalSubmodule K GLₙ hPD hG T₀ iG hiG I e₀ hcG
    ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
    let J := twistOperator Γ Θ hΘ μQ hΘμ
    ∃ c : ℝ, 0 < c ∧
    ∀ (φloc : (i : Place K) → GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
      (floc : (i : Place K) → GeneralLinear n (placeCompletion K i) → ℂ),
      (∀ i ∈ S, Continuous (φloc i) ∧ HasCompactSupport (φloc i)) →
      (∀ i ∈ S, Continuous (floc i) ∧ HasCompactSupport (floc i)) →
      (∀ i ∈ S, AreConcordant (localGalois K L σ i) l (μF i) (μE i) (φloc i) (floc i)) →
    ∀ φ₁ φ₂ : C_c(AdelicGroupPoints K Wₙ, ℂ),
      (∀ h₁ : Integrable φ₁ μW, IsHilbertSchmidt
        (fullAEL2CuspidalIntegratedAction K Wₙ hPD hW T₀ iW hiW I e₀ hcW μW φ₁ h₁)) →
      (∀ h₂ : Integrable φ₂ μW, IsHilbertSchmidt
        (fullAEL2CuspidalIntegratedAction K Wₙ hPD hW T₀ iW hiW I e₀ hcW μW φ₂ h₂)) →
      (∀ (P : ProperRationalParabolic Wₙ) (x y : AdelicGroupPoints K Wₙ),
        ∫ m, φ₂ (x * (m : AdelicGroupPoints K Wₙ) * y)
          ∂properParabolicHaarMeasure K Wₙ hPD hW P = 0) →
    let φ : AdelicGroupPoints K Wₙ → ℂ := fun g => ∫ a, φ₁ a * φ₂ (a⁻¹ * g) ∂μW
    ∀ v : Langlands.Global.FinitePlace K,
      (∀ g ∈ tsupport φ, IsSigmaElliptic (localGalois K L σ (.inr v)) l
        (localPointsEquiv K L n (.inr v) (atPlace K Wₙ (.inr v) g))) →
    ∀ f₁ f₂ : C_c(AdelicGroupPoints K GLₙ, ℂ),
      (∀ h₁ : Integrable f₁ μG, IsHilbertSchmidt
        (fullAEL2CuspidalIntegratedAction K GLₙ hPD hG T₀ iG hiG I e₀ hcG μG f₁ h₁)) →
      (∀ h₂ : Integrable f₂ μG, IsHilbertSchmidt
        (fullAEL2CuspidalIntegratedAction K GLₙ hPD hG T₀ iG hiG I e₀ hcG μG f₂ h₂)) →
      (∀ (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints K GLₙ),
        ∫ m, f₂ (x * (m : AdelicGroupPoints K GLₙ) * y)
          ∂properParabolicHaarMeasure K GLₙ hPD hG P = 0) →
    let f : AdelicGroupPoints K GLₙ → ℂ := fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μG
    (∀ g ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n g)))) →
    IsAdelicFactorization K S (fun i p => φloc i (localPointsEquiv K L n i p))
      (localIntegralFamily K L n) φ →
    IsAdelicFactorization K S (fun i p => floc i (localGLEquiv K n i p))
      (glIntegralFamily K n) f →
    ∃ (hφ : Integrable φ μW) (hf : Integrable f μG),
      let RW := haarQuotientL2IntegratedAction K Wₙ T₀ iW hiW I e₀ hcW μW φ hφ
      let RG := haarQuotientL2IntegratedAction K GLₙ T₀ iG hiG I e₀ hcG μG f hf
      IsTraceClass RW ∧ IsTraceClass RG ∧ (∀ x, RW x ∈ SW) ∧ (∀ x, RG x ∈ SG) ∧
        operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

-- Resolve the group scheme instances while the group constructions are reducible.
private abbrev weilConvolutionRange (K L : Type u) [Field K] [NumberField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (n : ℕ) :=
  convolution_cuspidalRange K Wₙ

private abbrev glConvolutionRange (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  convolution_cuspidalRange K GLₙ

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
set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem uniformBasePlaceConcordantConvolutionTrace :
    UniformBasePlaceConcordantConvolutionTraceStatement.{u} := by
  intro hMatch hCompare K _ _ L _ _ _ _ σ l hcyc n hPD hG hW T₀ iG hiG hIndexG iW hiW hIndexW
    I hI e₀ hcG hcW hHaarW hHaarG hUnit hFix S hInf μF μE hHaar hUnits μW μG Θ Γ μQ SW SG
    hΘ hΘμ J
  obtain ⟨c, hc, hMatchAtPlaces⟩ :=
    @hMatch K _ _ L _ _ _ _ σ l hcyc n T₀ iG hiG hIndexG iW hiW hIndexW
      I hI e₀ hcG hcW hHaarW hHaarG hUnit S hInf μF μE hHaar hUnits
  refine ⟨c, hc, ?_⟩
  intro φloc floc hφloc hfloc hConcord φ₁ φ₂ hHSφ₁ hHSφ₂ hVanW φ v hEllW
    f₁ f₂ hHSf₁ hHSf₂ hVanG f hEllG hFactorW hFactorG
  let w : Langlands.Global.FinitePlace L := (AdelicFunctoriality.placeAbove L v).1
  have hOrbital := hMatchAtPlaces φloc floc hφloc hfloc hConcord φ f hFactorW hFactorG w v
  have hCompareHere := @hCompare K _ _ L _ _ _ _ σ l hcyc n hPD hW T₀ iW hiW hIndexW
    I hI e₀ hcW hHaarW hFix hG T₀ iG hiG hIndexG I hI e₀ hcG hHaarG
  with_reducible
    have hCompareFactors := hCompareHere φ₁ φ₂
  with_reducible
    have hCompareUpper := hCompareFactors hHSφ₁ hHSφ₂ hVanW
  with_reducible
    have hCompareLower := hCompareUpper v hEllW f₁ f₂ hHSf₁ hHSf₂ hVanG
  with_reducible
    have hCompareTests := hCompareLower hEllG
  have hNorm := hOrbital.1
  have hOffNorm := hOrbital.2
  have hTraceForScalar := hCompareTests (c : ℂ)
  with_reducible
    have hTraceAtNorms := hTraceForScalar fun r hr q hq y hy hell =>
      hNorm r hr q hq y hy (Or.inr hell)
  with_reducible
    have hTrace := hTraceAtNorms hOffNorm
  obtain ⟨hΘ', hΘμ', hφ, hf, hTW, hTG, hTrace⟩ := hTrace
  have hRangeW := @weilConvolutionRange K L _ _ _ _ _ n hPD hW T₀ iW hiW hIndexW I hI e₀
    hcW hHaarW φ₁ φ₂ hφ hVanW
  have hRangeG := @glConvolutionRange K _ _ n hPD hG T₀ iG hiG hIndexG I hI e₀ hcG hHaarG
    f₁ f₂ hf hVanG
  exact ⟨hφ, hf, hTW, hTG, hRangeW, hRangeG, hTrace⟩

end Langlands.TraceFormula
