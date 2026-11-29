import Langlands.TraceFormula.UniformMatchedSmoothingAcrossLevels
import Langlands.TraceFormula.MatchedAdelicArchimedeanConvolution

/-! # Uniform trace comparison for a matched pair of archimedean convolutions -/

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

private local instance uniformConvolutionAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance uniformConvolutionSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "G" => cyclicBaseGroup K n
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "eF" => GeneralLinearGroupPoints.adelicHomeomorph K n
set_option hygiene false in
local notation "eE" => cyclicWeilAdelicHomeomorph K L r

section FixedLevel

variable (s : Finset (FinitePlace K))

set_option hygiene false in
local notation "S" => numberFieldLevelPlaces K s
set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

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

/-- For fixed local Haar data, the two simple trace formula inputs give one
positive trace comparison constant for these matched adelic tensors. The
finite inputs require cusp forms at the auxiliary places and elliptic support at
a common finite base place. -/
def UniformMatchedConvolutionTraceStatement (σ : L ≃ₐ[K] L) (l : ℕ)
    {mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
    {mL : ∀ w : InfinitePlace L, Measure (GeneralLinear (r + 1) w.Completion)}
    (A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL)
    (H : CyclicLocalHaarData K L n) : Prop := by
  exact GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
    IsCyclicAlgebra σ l →
    UnitConcordanceOutsideLevel K L r s σ l →
    (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) →
    (∀ w : InfinitePlace L, (mL w).IsHaarMeasure) →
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
      ∀ P : CyclicMatchedFiniteTests K L r σ l H s,
        let f₀ : AdelicGroupPoints K G → ℂ := fun x =>
          test K n s (archimedeanTensorTest K n (fun a => (A.lower a).value)) P.lower (eF x)
        let φ₀ : AdelicGroupPoints K W → ℂ := fun x =>
          test L n SU (archimedeanTensorTest L n (fun w => (A.upper w).value)) P.upper (eE x)
        ∃ (hφ : Integrable φ₀ Measure.haar) (hf : Integrable f₀ Measure.haar),
          let RW := haarQuotientL2IntegratedAction K W T iW hiW I e hcW Measure.haar φ₀ hφ
          let RG := haarQuotientL2IntegratedAction K G T iG hiG I e hcG Measure.haar f₀ hf
          IsTraceClass RW ∧ IsTraceClass RG ∧
            (∀ x, RW x ∈ fullAEL2CuspidalSubmodule K W hPD hW T iW hiW I e hcW) ∧
            (∀ x, RG x ∈ fullAEL2CuspidalSubmodule K G hPD hG T iG hiG I e hcG) ∧
            operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem uniformMatchedConvolutionTrace (σ : L ≃ₐ[K] L) (l : ℕ)
    {mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
    {mL : ∀ w : InfinitePlace L, Measure (GeneralLinear (r + 1) w.Completion)}
    (A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL)
    (H : CyclicLocalHaarData K L (r + 1)) :
    UniformMatchedConvolutionTraceStatement K L r s σ l A H := by
  intro hGM hTF hσ hUnits hInf hmL hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hUnit hFix
    Θ Γ μQ hΘ hΘμ J
  have hmF (a : InfinitePlace K) : (mF a).IsHaarMeasure := (hInf a).1 ▸ H.base_haar (.inl a)
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := hW.smooth
    infer_instance
  let mW : Measure (AdelicGroupPoints K W) := Measure.haar
  let mG : Measure (AdelicGroupPoints K G) := Measure.haar
  obtain ⟨c, hc, hcmp⟩ := @uniformBasePlaceConcordantConvolutionTrace hGM hTF
    K _ _ L _ _ _ _ σ l hσ n hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hUnit hFix
    S (infinite_mem_numberFieldLevelPlaces K s) H.base H.upper
    (fun p _ => ⟨H.base_haar p, H.upper_haar p⟩) hUnits hΘ hΘμ
  refine ⟨c, hc, ?_⟩
  intro P f₀ φ₀
  let f := P.lower
  let φ := P.upper
  let v := P.ellipticPlace
  let aux := P.lowerCuspidalPlace
  let auxE := P.upperCuspidalPlace
  let b := fun a => (A.lower a).value
  let β := fun w => (A.upper w).value
  let floc := baseMatrixTensorFactors K n s b f
  let φloc := weilMatrixTensorFactors K L n s β φ
  have hFactLocal := baseChangeLocalTensorTest K L n s b f β φ
  have hMatch (p : Place K) (hp : p ∈ S) :
      AreConcordant (localGalois K L σ p) l (H.base p) (H.upper p) (φloc p) (floc p) := by
    cases p with
    | inl a =>
      dsimp only [φloc, floc]
      rw [baseMatrixTensorFactors_infinite, weilMatrixTensorFactors_infinite, (hInf a).1, (hInf a).2]
      exact A.matching a
    | inr q =>
      let p : s := ⟨q, (finite_mem_numberFieldLevelPlaces K s q).mp hp⟩
      dsimp only [φloc, floc]
      rw [baseMatrixTensorFactors_finite K n s b f p, weilMatrixTensorFactors_finite K L n s β φ p]
      exact P.matching p
  let νF := infiniteAdelicProductHaar K n mF
  let νE := infiniteAdelicProductHaar L n mL
  let : νF.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n mF
  let : νE.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar L n mL
  let aF₂ := archimedeanConvolutionRight K n mF A.lower
  let aE₂ := archimedeanConvolutionRight L n mL A.upper
  obtain ⟨aF, bF, hF₀⟩ := exists_globalizationTensorConvolution K n s eF mG νF
    (archimedeanConvolutionLeft K n mF A.lower) aF₂ (archimedeanTensorTest K n b)
    (archimedeanConvolutionTensor K n mF A.lower) f
  obtain ⟨aE, bE, hE₀⟩ := exists_globalizationTensorConvolution L n SU eE mW νE
    (archimedeanConvolutionLeft L n mL A.upper) aE₂ (archimedeanTensorTest L n β)
    (archimedeanConvolutionTensor L n mL A.upper) φ
  let f₁ := pullbackCompactAdelicTensor K n (eF).toHomeomorph aF bF
  let φ₁ := pullbackCompactAdelicTensor L n (eE).toHomeomorph aE bE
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
      test K n s (archimedeanTensorTest K n (fun a => (A.lower a).rightTest)) f :=
    adelicTestTensor_eq_globalizationTest K n s _ aF₂ (fun _ => rfl) f
  have hRightE : adelicTestTensor L n aE₂ bE₂ =
      test L n SU (archimedeanTensorTest L n (fun w => (A.upper w).rightTest)) φ :=
    adelicTestTensor_eq_globalizationTest L n SU _ aE₂ (fun _ => rfl) φ
  have hvanF (Q : ProperRationalParabolic G) (x y : AdelicGroupPoints K G) :
      ∫ z, f₂ (x * (z : AdelicGroupPoints K G) * y) ∂properParabolicHaarMeasure K G hPD hG Q = 0 := by
    simp only [f₂, pullbackCompactAdelicTensor_apply, hRightF]
    exact globalizationTensorRadicalVanishing K n s _ f aux P.lower_cuspidal hPD hG Q x y
  have hvanE (Q : ProperRationalParabolic W) (x y : AdelicGroupPoints K W) :
      ∫ z, φ₂ (x * (z : AdelicGroupPoints K W) * y) ∂properParabolicHaarMeasure K W hPD hW Q = 0 := by
    simp only [φ₂, pullbackCompactAdelicTensor_apply, hRightE]
    exact weilGlobalizationTensorRadicalVanishing K L r SU _ φ auxE P.upper_cuspidal hPD hW Q x y
  have hfg : convolutionIntegral mG f₁ f₂ = f₀ := hF₀
  have heg : convolutionIntegral mW φ₁ φ₂ = φ₀ := hE₀
  have hfacF : IsAdelicFactorization K S (baseTensorLocalFactors K n s b f)
      (glIntegralFamily K n) (convolutionIntegral mG f₁ f₂) := by
    rw [hfg]
    exact baseTensor_isAdelicFactorization K n s b f
  have hfacE : IsAdelicFactorization K S (weilTensorLocalFactors K L n s β φ)
      (localIntegralFamily K L n) (convolutionIntegral mW φ₁ φ₂) := by
    rw [heg]
    simpa only [φ₀, cyclicWeilAdelicHomeomorph_apply] using
      weilTensor_isAdelicFactorization K L n s β φ
  have heF := baseTensor_support K r s b f (convolutionIntegral mG f₁ f₂) v hfacF P.lower_elliptic
  have heE := weilTensor_support K L r s β φ σ l (convolutionIntegral mW φ₁ φ₂) v hfacE P.upper_elliptic
  have hFraw : IsAdelicFactorization K S (fun i x => floc i (localGLEquiv K n i x))
      (glIntegralFamily K n) (convolutionIntegral mG f₁ f₂) := by
    simpa only [floc, baseMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply] using hfacF
  have hEraw : IsAdelicFactorization K S (fun i x => φloc i (localPointsEquiv K L n i x))
      (localIntegralFamily K L n) (convolutionIntegral mW φ₁ φ₂) := by
    simpa only [φloc, weilMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply] using hfacE
  have key := hcmp φloc floc (fun p hp => (hFactLocal p hp).2) (fun p hp => (hFactLocal p hp).1)
    hMatch φ₁ φ₂ hσ₁ hσ₂ hvanE v.1 heE f₁ f₂ hπ₁ hπ₂ hvanF heF hEraw hFraw
  change ∃ (hφ : Integrable (convolutionIntegral mW φ₁ φ₂) mW)
      (hf : Integrable (convolutionIntegral mG f₁ f₂) mG), _ at key
  rw [← hfg, ← heg]
  exact key

end FixedLevel

section Enlargements

set_option hygiene false in
local notation "SU[" s "]" => numberFieldExceptionalPreimage (L := L) s

variable {K L r}

omit [NumberField L] in
private theorem unitConcordanceForLargerLevel {s t : Finset (FinitePlace K)} (hst : s ⊆ t)
    {σ : L ≃ₐ[K] L} {l : ℕ} (h : UnitConcordanceOutsideLevel K L r s σ l) :
    UnitConcordanceOutsideLevel K L r t σ l := by
  intro v hv
  exact h v (fun hvs => hv ((finite_mem_numberFieldLevelPlaces K t v).mpr
    (hst ((finite_mem_numberFieldLevelPlaces K s v).mp hvs))))

variable (K L r)

variable (s₀ : Finset (FinitePlace K)) (σ : L ≃ₐ[K] L) (l : ℕ)
  {mF : ∀ a : InfinitePlace K, Measure (GeneralLinear (r + 1) a.Completion)}
  {mL : ∀ w : InfinitePlace L, Measure (GeneralLinear (r + 1) w.Completion)}
  (A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL) (H : CyclicLocalHaarData K L (r + 1))

/-- With fixed Haar choices and archimedean convolution data, one positive scalar compares the
traces on all finite levels containing the starting level. -/
def UniformMatchedConvolutionAcrossLevelsStatement : Prop := by
  exact GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
    GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
    IsCyclicAlgebra σ l →
    UnitConcordanceOutsideLevel K L r s₀ σ l → CyclicFiniteHaarNormalization K L r H →
    (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) →
    (∀ w : InfinitePlace L, (mL w).IsHaarMeasure) →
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
        ∀ P : CyclicMatchedFiniteTests K L r σ l H s,
          let f : AdelicGroupPoints K G → ℂ := fun x =>
            test K (r + 1) s (archimedeanTensorTest K (r + 1) (fun a => (A.lower a).value)) P.lower (eF x)
          let φ : AdelicGroupPoints K W → ℂ := fun x =>
            test L (r + 1) SU[s] (archimedeanTensorTest L (r + 1) (fun w => (A.upper w).value)) P.upper (eE x)
          ∃ (hφ : Integrable φ Measure.haar) (hf : Integrable f Measure.haar),
            let RW := haarQuotientL2IntegratedAction K W T iW hiW I e hcW Measure.haar φ hφ
            let RG := haarQuotientL2IntegratedAction K G T iG hiG I e hcG Measure.haar f hf
            IsTraceClass RW ∧ IsTraceClass RG ∧
              (∀ x, RW x ∈ fullAEL2CuspidalSubmodule K W hPD hW T iW hiW I e hcW) ∧
              (∀ x, RG x ∈ fullAEL2CuspidalSubmodule K G hPD hG T iG hiG I e hcG) ∧
              operatorTrace (RW ∘L J) = (c : ℂ) * operatorTrace RG

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem uniformMatchedConvolutionAcrossLevels :
    UniformMatchedConvolutionAcrossLevelsStatement K L r s₀ σ l A H := by
  classical
  intro hGM hTF hσ hUnit hvol hInf hmL hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hunit hfix
    Θ Γ μQ hΘ hΘμ J
  let : IsAffine (W).X.left := by
    let : IsAffineHom (W).X.hom := hW.isAffineHom
    exact isAffine_of_isAffineHom (W).X.hom
  let : LocallyOfFiniteType (W).X.hom := by
    let : Smooth (W).X.hom := hW.smooth
    infer_instance
  let Levels := {s : Finset (FinitePlace K) // s₀ ⊆ s}
  let Tests := Σ s : Levels, CyclicMatchedFiniteTests K L r σ l H s.1
  let F (x : Tests) : AdelicGroupPoints K G → ℂ := fun g =>
    test K (r + 1) x.1.1 (archimedeanTensorTest K (r + 1) (fun a => (A.lower a).value)) x.2.lower (eF g)
  let E (x : Tests) : AdelicGroupPoints K W → ℂ := fun g =>
    test L (r + 1) SU[x.1.1] (archimedeanTensorTest L (r + 1) (fun w => (A.upper w).value)) x.2.upper (eE g)
  let R := haarQuotientL2IntegratedAction K G T iG hiG I e hcG Measure.haar
  let U := haarQuotientL2IntegratedAction K W T iW hiW I e hcW Measure.haar
  let SW := fullAEL2CuspidalSubmodule K W hPD hW T iW hiW I e hcW
  let SG := fullAEL2CuspidalSubmodule K G hPD hG T iG hiG I e hcG
  let good (c : ℝ) (x : Tests) : Prop :=
    ∃ (hE : Integrable (E x) Measure.haar) (hF : Integrable (F x) Measure.haar),
      IsTraceClass (U (E x) hE) ∧ IsTraceClass (R (F x) hF) ∧
      (∀ y, U (E x) hE y ∈ SW) ∧ (∀ y, R (F x) hF y ∈ SG) ∧
      operatorTrace (U (E x) hE ∘L J) = (c : ℂ) * operatorTrace (R (F x) hF)
  have hLevel (s : Levels) : ∃ c : ℝ, 0 < c ∧ ∀ P, good c ⟨s, P⟩ := by
    have hu := unitConcordanceForLargerLevel s.2 hUnit
    exact @uniformMatchedConvolutionTrace K L _ _ _ _ _ _ r s.1 σ l mF mL A H
      hGM hTF hσ hu hInf hmL hPD hG hW T iG hiG _ iW hiW _ I _ e hcG hcW _ _ hunit hfix hΘ hΘμ
  have hI (x : Tests) : ∃ c, good c x := by
    obtain ⟨c, -, hco⟩ := hLevel x.1
    exact ⟨c, hco x.2⟩
  choose d hE hF hd using hI
  let TW (x : Tests) := operatorTrace (U (E x) (hE x) ∘L J)
  let TG (x : Tests) := operatorTrace (R (F x) (hF x))
  have hmove (x : Tests) (s : Levels) (hxs : x.1.1 ⊆ s.1) (c : ℝ)
      (ht : ∀ P, good c ⟨s, P⟩) : TW x = (c : ℂ) * TG x := by
    let P := x.2.pad hxs (unitConcordanceForLargerLevel x.1.2 hUnit) hvol
    let y : Tests := ⟨s, P⟩
    have h1 : E y = E x := by
      funext g
      exact congrArg (fun h : C_c(AdelicGL L (r + 1), ℂ) => h (eE g))
        (globalizationTest_padFiniteTensor L (r + 1) (numberFieldExceptionalPreimage_mono K L hxs)
          (archimedeanTensorTest L (r + 1) (fun w => (A.upper w).value)) x.2.upper)
    have h2 : F y = F x := by
      funext g
      exact congrArg (fun h : C_c(AdelicGL K (r + 1), ℂ) => h (eF g))
        (globalizationTest_padFiniteTensor K (r + 1) hxs (archimedeanTensorTest K (r + 1) (fun a => (A.lower a).value))
          x.2.lower)
    have hy := ht P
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
  refine ⟨c, hc, fun s hs P => ?_⟩
  let x : Tests := ⟨⟨s, hs⟩, P⟩
  exact ⟨hE x, hF x, (hd x).1, (hd x).2.1, (hd x).2.2.1, (hd x).2.2.2.1, htrace x⟩

end Enlargements

end Langlands.TraceFormula
