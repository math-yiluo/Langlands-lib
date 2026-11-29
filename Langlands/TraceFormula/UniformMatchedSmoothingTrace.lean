import Langlands.TraceFormula.BaseChangeTensorTraceInputs
import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.TraceFormula.UniformBasePlaceConcordantConvolutionTrace
import Langlands.TraceFormula.AdelicFactorizationLocalControl
import Langlands.BaseChange.EllipticSupport

/-! # Uniform trace comparison for the matched smooth adelic tensors -/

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

private local instance matchingSmoothAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance matchingSmoothSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (s : Finset (FinitePlace K))

local notation "n" => (r + 1)
local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "S" => numberFieldLevelPlaces K s
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
local notation "eF" => GeneralLinearGroupPoints.adelicHomeomorph K n
local notation "eE" => cyclicWeilAdelicHomeomorph K L r

/-- The normalized local integral indicators match at every finite place outside the level. -/
def UnitConcordanceOutsideLevel (σ : L ≃ₐ[K] L) (l : ℕ) : Prop :=
  ∀ v : FinitePlace K, (Sum.inr v : Place K) ∉ S →
    ∀ (μFv : Measure (GeneralLinear n (placeCompletion K (.inr v))))
      (μEv : Measure (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)))),
      μFv.IsHaarMeasure → μEv.IsHaarMeasure →
      μFv (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)) = 1 →
      μEv (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)) = 1 →
      AreConcordant (localGalois K L σ (.inr v)) l μFv μEv
        ((Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) :
          Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v)))).indicator 1)
        ((Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
          (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring) :
          Set (GeneralLinear n (placeCompletion K (.inr v)))).indicator 1)

section AnalyticInputs

private theorem baseTensor_support (b : ∀ a : InfinitePlace K, C_c(GeneralLinear n a.Completion, ℂ))
    (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL K n p)) (g : AdelicGroupPoints K G → ℂ) (v : s)
    (hfac : IsAdelicFactorization K S (baseTensorLocalFactors K n s b f) (glIntegralFamily K n) g)
    (hEll : IsEllipticSupported (F := v.1.adicCompletion K) (f v : FiniteLocalGL K n v → ℂ)) :
    ∀ x ∈ tsupport g, IsRegularElliptic
      (FiniteAdelicGL.localProjection K n v.1 (AdelicGL.finite K n (eF x))) := by
  intro x hx
  have hv := (finite_mem_numberFieldLevelPlaces K s v.1).mpr v.2
  have hs := (adelicFactorizationLocalControl K G S g _ _ hfac).1 (.inr v.1) hv x hx
  let f₀ := TestFunction.pullback (localGLHomeomorph K n (.inr v.1)).toHomeomorph (f v)
  have hf₀ : baseTensorLocalFactors K n s b f (.inr v.1) = (f₀ : _ → ℂ) := by
    funext y
    change baseTensorLocalFactors K n s b f (.inr v.1) y = f v (localGLEquiv K n (.inr v.1) y)
    simp only [baseTensorLocalFactors, tensorLocalFactors, dite_eq_left v.2]
  rw [hf₀, TestFunction.tsupport_eq_support] at hs
  change IsRegularElliptic (finiteComponent K n v.1 (eF x))
  rw [finiteComponent_adelicHomeomorph K n v.1 x]
  exact hEll _ hs

private theorem weilTensor_support (β : ∀ a : InfinitePlace L, C_c(GeneralLinear n a.Completion, ℂ))
    (φ : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) (σ : L ≃ₐ[K] L) (l : ℕ)
    (g : AdelicGroupPoints K W → ℂ) (v : s)
    (hfac : IsAdelicFactorization K S (weilTensorLocalFactors K L n s β φ) (localIntegralFamily K L n) g)
    (hEll : IsSigmaEllipticSupported (localGalois K L σ (.inr v.1)) l
      (finiteWeilLocalTensorTest K L n s φ v)) :
    ∀ x ∈ tsupport g, IsSigmaElliptic (localGalois K L σ (.inr v.1)) l
      (localPointsEquiv K L n (.inr v.1) (atPlace K W (.inr v.1) x)) := by
  intro x hx
  have hv := (finite_mem_numberFieldLevelPlaces K s v.1).mpr v.2
  have hs := (adelicFactorizationLocalControl K W S g _ _ hfac).1 (.inr v.1) hv x hx
  let φ₀ := TestFunction.pullback (localPointsHomeomorph K L n (.inr v.1)).toHomeomorph
    (finiteWeilLocalTensorTest K L n s φ v)
  have hφ₀ : weilTensorLocalFactors K L n s β φ (.inr v.1) = (φ₀ : _ → ℂ) := by
    funext y
    have h := congrFun (weilMatrixTensorFactors_finite K L n s β φ v)
      (localPointsEquiv K L n (.inr v.1) y)
    change weilTensorLocalFactors K L n s β φ (.inr v.1) y =
      finiteWeilLocalTensorTest K L n s φ v (localPointsEquiv K L n (.inr v.1) y)
    simpa only [weilMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply] using h
  rw [hφ₀, TestFunction.tsupport_eq_support] at hs
  exact hEll _ hs

end AnalyticInputs

section Trace


/-- For fixed local Haar data, the two simple trace formula inputs give one
positive trace comparison constant for these matched adelic tensors. The
finite inputs require cusp forms at the auxiliary places and elliptic support at
a common finite base place. -/
def UniformMatchedSmoothingTraceStatement (σ : L ≃ₐ[K] L) (m : ℕ)
    {μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion)}
    (A : MatchedAdelicArchimedeanSmoothing K L n σ m μF)
    (H : CyclicLocalHaarData K L n) : Prop := by
  exact GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
    IsCyclicAlgebra σ (m + 1) →
    UnitConcordanceOutsideLevel K L r s σ (m + 1) →
    (∀ a : InfinitePlace K, H.base (.inl a) = μF a ∧ H.upper (.inl a) = A.μE a) →
    ∀ (hPD : ParabolicDynamicStatement.{u})
      (hG : IsConnectedReductive G) (hW : IsConnectedReductive W)
      (T : CommGroupScheme (Spec (CommRingCat.of K)))
      (iG : T.toGrp ⟶ G) (hiG : Function.Injective (characterRestrict iG))
      [(characterRestrict iG).range.FiniteIndex]
      (iW : T.toGrp ⟶ W) (hiW : Function.Injective (characterRestrict iW))
      [(characterRestrict iW).range.FiniteIndex]
      (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
      (hcG : IsCentral iG) (hcW : IsCentral iW)
      [(Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
      [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant],
      iW = iG ≫ AffineWeil.unit K L G →
      iW ≫ (unitGaloisAut K L G σ).asIso.hom = iW →
      let Θ := adelicAut K (unitGaloisAut K L G σ)
      let Γ := positiveRationalSubgroup K W T iW
      let μQ := positiveRationalQuotientHaarMeasure K W T iW
      ∀ (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
        (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ),
      let J := twistOperator Γ Θ hΘ μQ hΘμ
      ∃ c : ℝ, 0 < c ∧
      ∀ (v aux : s) (auxE : SU) (k : ℕ)
        (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL K n p))
        (φ : ∀ q : SU, SchwartzBruhat (FiniteLocalGL L n q)),
        (∀ p : s, AreConcordant (localGalois K L σ (.inr p.1)) (m + 1)
          (H.base (.inr p.1)) (H.upper (.inr p.1)) (finiteWeilLocalTensorTest K L n s φ p) (f p)) →
        HasVanishingConstantTerms (f aux : FiniteLocalGL K n aux → ℂ) →
        HasVanishingConstantTerms (φ auxE : FiniteLocalGL L n auxE → ℂ) →
        IsEllipticSupported (F := v.1.adicCompletion K) (f v : FiniteLocalGL K n v → ℂ) →
        IsSigmaEllipticSupported (localGalois K L σ (.inr v.1)) (m + 1)
          (finiteWeilLocalTensorTest K L n s φ v) →
        let f₀ : AdelicGroupPoints K G → ℂ := fun x =>
          test K n s (archimedeanTensorTest K n (A.lower (k + 1))) f (eF x)
        let φ₀ : AdelicGroupPoints K W → ℂ := fun x =>
          test L n SU (archimedeanTensorTest L n (A.upper (k + 1))) φ (eE x)
        ∃ (hφ : Integrable φ₀ Measure.haar) (hf : Integrable f₀ Measure.haar),
          let RW := haarQuotientL2IntegratedAction K W T iW hiW I e hcW Measure.haar φ₀ hφ
          let RG := haarQuotientL2IntegratedAction K G T iG hiG I e hcG Measure.haar f₀ hf
          IsTraceClass RW ∧ IsTraceClass RG ∧
            (∀ x, RW x ∈ fullAEL2CuspidalSubmodule K W hPD hW T iW hiW I e hcW) ∧
            (∀ x, RG x ∈ fullAEL2CuspidalSubmodule K G hPD hG T iG hiG I e hcG) ∧
            operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem uniformMatchedSmoothingTrace (σ : L ≃ₐ[K] L) (m : ℕ)
    {μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion)}
    (A : MatchedAdelicArchimedeanSmoothing K L n σ m μF)
    (H : CyclicLocalHaarData K L n) :
    UniformMatchedSmoothingTraceStatement K L r s σ m A H := by
  intro hGM hTF hσ hUnits hInf hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hUnit hFix
    Θ Γ μQ hΘ hΘμ J
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := hW.smooth
    infer_instance
  let mW : Measure (AdelicGroupPoints K W) := Measure.haar
  let mG : Measure (AdelicGroupPoints K G) := Measure.haar
  obtain ⟨c, hc, hcmp⟩ := @uniformBasePlaceConcordantConvolutionTrace hGM hTF
    K _ _ L _ _ _ _ σ (m + 1) hσ n hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hUnit hFix
    S (infinite_mem_numberFieldLevelPlaces K s) H.base H.upper
    (fun p _ => ⟨H.base_haar p, H.upper_haar p⟩) hUnits hΘ hΘμ
  refine ⟨c, hc, ?_⟩
  intro v aux auxE k f φ hLocal hCuspF hCuspE hEllF hEllE f₀ φ₀
  let b := A.lower (k + 1)
  let β := A.upper (k + 1)
  let floc := baseMatrixTensorFactors K n s b f
  let φloc := weilMatrixTensorFactors K L n s β φ
  have hFactLocal := baseChangeLocalTensorTest K L n s b f β φ
  have hMatch (p : Place K) (hp : p ∈ S) :
      AreConcordant (localGalois K L σ p) (m + 1) (H.base p) (H.upper p) (φloc p) (floc p) := by
    cases p with
    | inl a =>
      dsimp only [φloc, floc]
      rw [baseMatrixTensorFactors_infinite, weilMatrixTensorFactors_infinite, (hInf a).1, (hInf a).2]
      exact A.matching (k + 1) a
    | inr q =>
      let p : s := ⟨q, (finite_mem_numberFieldLevelPlaces K s q).mp hp⟩
      dsimp only [φloc, floc]
      rw [baseMatrixTensorFactors_finite K n s b f p, weilMatrixTensorFactors_finite K L n s β φ p]
      exact hLocal p
  obtain ⟨aF, bF, aE, bE, hrF, hrE, hfacF, hfacE⟩ :=
    baseChangeSmoothingGlobalization K L r s A f φ mG mW k
  let f₁ := pullbackCompactAdelicTensor K n (eF).toHomeomorph aF bF
  let φ₁ := pullbackCompactAdelicTensor L n (eE).toHomeomorph aE bE
  let aF₂ := archimedeanSmoothTensor (A.lower k) (A.lower_smooth k)
  let aE₂ := archimedeanSmoothTensor (A.upper k) (A.upper_smooth k)
  let bF₂ := compactFiniteGlobalizationTest K n s f
  let bE₂ := compactFiniteGlobalizationTest L n SU φ
  let f₂ := pullbackCompactAdelicTensor K n (eF).toHomeomorph aF₂ bF₂
  let φ₂ := pullbackCompactAdelicTensor L n (eE).toHomeomorph aE₂ bE₂
  have hσ₁ := weilGeneralLinearTensorHilbertSchmidt K L r hPD hW T iW hiW I e hcW aE bE
  have hσ₂ := weilGeneralLinearTensorHilbertSchmidt K L r hPD hW T iW hiW I e hcW aE₂ bE₂
  have hπ₁ := generalLinearTensorCuspidalHilbertSchmidt_of_pos K n (Nat.succ_pos r) hPD hG
    T iG hiG I e hcG aF bF
  have hπ₂ := generalLinearTensorCuspidalHilbertSchmidt_of_pos K n (Nat.succ_pos r) hPD hG
    T iG hiG I e hcG aF₂ bF₂
  have hRightF : adelicTestTensor K n aF₂ bF₂ =
      test K n s (archimedeanTensorTest K n (A.lower k)) f :=
    adelicTestTensor_eq_globalizationTest K n s _ aF₂ (fun _ => rfl) f
  have hRightE : adelicTestTensor L n aE₂ bE₂ =
      test L n SU (archimedeanTensorTest L n (A.upper k)) φ :=
    adelicTestTensor_eq_globalizationTest L n SU _ aE₂ (fun _ => rfl) φ
  have hvanF (P : ProperRationalParabolic G) (x y : AdelicGroupPoints K G) :
      ∫ z, f₂ (x * (z : AdelicGroupPoints K G) * y) ∂properParabolicHaarMeasure K G hPD hG P = 0 := by
    simp only [f₂, pullbackCompactAdelicTensor_apply, hRightF]
    exact globalizationTensorRadicalVanishing K n s _ f aux hCuspF hPD hG P x y
  have hvanE (P : ProperRationalParabolic W) (x y : AdelicGroupPoints K W) :
      ∫ z, φ₂ (x * (z : AdelicGroupPoints K W) * y) ∂properParabolicHaarMeasure K W hPD hW P = 0 := by
    simp only [φ₂, pullbackCompactAdelicTensor_apply, hRightE]
    exact weilGlobalizationTensorRadicalVanishing K L r SU _ φ auxE hCuspE hPD hW P x y
  have heF := baseTensor_support K r s b f (convolutionIntegral mG f₁ f₂) v hfacF hEllF
  have heE := weilTensor_support K L r s β φ σ (m + 1) (convolutionIntegral mW φ₁ φ₂) v hfacE hEllE
  have hFraw : IsAdelicFactorization K S (fun i x => floc i (localGLEquiv K n i x))
      (glIntegralFamily K n) (convolutionIntegral mG f₁ f₂) := by
    simpa only [floc, baseMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply] using hfacF
  have hEraw : IsAdelicFactorization K S (fun i x => φloc i (localPointsEquiv K L n i x))
      (localIntegralFamily K L n) (convolutionIntegral mW φ₁ φ₂) := by
    simpa only [φloc, weilMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply] using hfacE
  have key := hcmp φloc floc (fun p hp => (hFactLocal p hp).2) (fun p hp => (hFactLocal p hp).1)
    hMatch φ₁ φ₂ hσ₁ hσ₂ hvanE v.1 heE f₁ f₂ hπ₁ hπ₂ hvanF heF hEraw hFraw
  have hF₀ : convolutionIntegral mG f₁ f₂ = f₀ := by
    funext x
    rw [hfacF x]
    exact (baseTensor_isAdelicFactorization K n s b f x).symm
  have hE₀ : convolutionIntegral mW φ₁ φ₂ = φ₀ := by
    funext x
    rw [hfacE x]
    change _ = test L n SU (archimedeanTensorTest L n β) φ (eE x)
    rw [cyclicWeilAdelicHomeomorph_apply]
    exact (weilTensor_isAdelicFactorization K L n s β φ x).symm
  change ∃ (hφ : Integrable (convolutionIntegral mW φ₁ φ₂) mW)
      (hf : Integrable (convolutionIntegral mG f₁ f₂) mG), _ at key
  rw [← hF₀, ← hE₀]
  exact key

end Trace

end Langlands.TraceFormula
