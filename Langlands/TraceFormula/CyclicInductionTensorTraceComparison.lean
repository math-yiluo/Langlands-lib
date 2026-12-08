import Langlands.TraceFormula.CyclicInductionUniformTraceComparison
import Langlands.TraceFormula.CyclicInductionRationalData
import Langlands.TraceFormula.BaseChangeSmoothingGlobalization
import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.TraceFormula.BaseChangeTensorTraceInputs
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.AdelicFactorizationLocalControl
import Langlands.TraceFormula.AdelicTensorConvolutionNormalization
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearCuspFormLocalVanishingProof
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.Representation.Unitary.IntegratedConvolutionProof

/-!
# The cyclic induction trace identity for adelic tensor tests

For a cyclic extension `L/K` of degree `l`, `H = GL_m` over `L` and `G = GL_{ml}` over `K`,
`CyclicInductionLevelTests` packages the trace identity `tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`
for convolutions `f = f₁ * f₂`, `φ = φ₁ * φ₂` with factorizations at a level `S`. This file
specializes it to tensor tests: archimedean tensors that are convolutions of two smooth
compactly supported kernels, local tests at a finite set `s` of finite places of `K`, and on
the upper side a finite linear combination of tensors over the places of `L` above `s` whose
local factors over each place of `K` combine to a single function. See
`CyclicInductionTensorTraceComparison.md`.
-/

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

section Helpers

/-- The topological support of a finite linear combination lies in the union of the
topological supports of the summands. -/
theorem tsupport_finsetSum_subset {X : Type*} [TopologicalSpace X] {Idx : Type*}
    [Fintype Idx] (c : Idx → ℂ) (g : Idx → X → ℂ) :
    tsupport (fun x => ∑ k, c k * g k x) ⊆ ⋃ k, tsupport (g k) := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun k => isClosed_tsupport _)
  intro x hx
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Set.mem_iUnion.mpr ⟨k, subset_tsupport _ (right_ne_zero_of_mul hk)⟩

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

set_option hygiene false in
local notation "GLn" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

/-- A smooth compactly supported archimedean kernel as a compactly supported continuous
function. -/
def kernelTest (a : ArchimedeanGL.SmoothCompactKernel F n) :
    C_c(InfiniteAdelicGL F n, ℂ) :=
  ⟨ArchimedeanGL.kernelToContinuousMap F n a, a.property⟩

/-- A finite linear combination of compactly supported locally constant finite tests. -/
def finiteTestSum {Idx : Type*} [Fintype Idx] (c : Idx → ℂ)
    (b : Idx → CompactFiniteGLTest F n) : CompactFiniteGLTest F n :=
  ⟨∑ k, c k • (b k).val, by
    have h : ((∑ k, c k • (b k).val : LocallyConstant (FiniteAdelicGL F n) ℂ) :
        FiniteAdelicGL F n → ℂ) = fun x => ∑ k, c k * (b k).val x := by
      funext x
      have h := congrFun (map_sum (LocallyConstant.coeFnAddMonoidHom (X := FiniteAdelicGL F n)
        (Y := ℂ)) (fun k => c k • (b k).val) Finset.univ) x
      simpa only [LocallyConstant.coeFnAddMonoidHom_apply, Finset.sum_apply,
        LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul] using h
    rw [HasCompactSupport, h]
    exact (isCompact_iUnion fun k => (b k).property).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_finsetSum_subset c fun k => ((b k).val : FiniteAdelicGL F n → ℂ))⟩

theorem finiteTestSum_apply {Idx : Type*} [Fintype Idx] (c : Idx → ℂ)
    (b : Idx → CompactFiniteGLTest F n) (x : FiniteAdelicGL F n) :
    (finiteTestSum F n c b).val x = ∑ k, c k * (b k).val x := by
  change (∑ k, c k • (b k).val : LocallyConstant (FiniteAdelicGL F n) ℂ) x = _
  have h := congrFun (map_sum (LocallyConstant.coeFnAddMonoidHom (X := FiniteAdelicGL F n)
    (Y := ℂ)) (fun k => c k • (b k).val) Finset.univ) x
  simpa only [LocallyConstant.coeFnAddMonoidHom_apply, Finset.sum_apply,
    LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul] using h

/-- Tensoring with a fixed archimedean kernel distributes over finite test sums. -/
theorem adelicTestTensor_finiteTestSum {Idx : Type*} [Fintype Idx]
    (a : ArchimedeanGL.SmoothCompactKernel F n) (c : Idx → ℂ)
    (b : Idx → CompactFiniteGLTest F n) (x : AdelicGL F n) :
    adelicTestTensor F n a (finiteTestSum F n c b) x =
      ∑ k, c k * adelicTestTensor F n a (b k) x := by
  simp only [adelicTestTensor, finiteTestSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The globalization tensor as an archimedean value times a finite test value. -/
private theorem test_eq_mul (s : Finset (Langlands.Global.FinitePlace F))
    (b : C_c(InfiniteAdelicGL F n, ℂ)) (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v))
    (x : AdelicGL F n) :
    test F n s b f x = b (AdelicGL.infinite F n x) *
      (compactFiniteGlobalizationTest F n s f).val (AdelicGL.finite F n x) := by
  rw [test_apply, mul_assoc]
  change _ = b (AdelicGL.infinite F n x) * finiteSchwartzTest F n s f (AdelicGL.finite F n x)
  rw [finiteSchwartzTest_apply]
  rfl

/-- An archimedean convolution tensored with any compactly supported locally constant finite
test is an adelic convolution of two smooth tensors, the right one with the given finite
test, after transport by a topological group isomorphism. -/
private theorem exists_tensorConvolution {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    (e : B ≃ₜ* AdelicGL F n) (mAd : Measure B) [mAd.IsHaarMeasure]
    (ν : Measure (InfiniteAdelicGL F n)) [ν.IsHaarMeasure]
    (a a' : ArchimedeanGL.SmoothCompactKernel F n) (b : C_c(InfiniteAdelicGL F n, ℂ))
    (hb : convolutionIntegral ν a.val.val a'.val.val = (b : InfiniteAdelicGL F n → ℂ))
    (b' : CompactFiniteGLTest F n) :
    ∃ (a₁ : ArchimedeanGL.SmoothCompactKernel F n) (b₁ : CompactFiniteGLTest F n),
      convolutionIntegral mAd (pullbackCompactAdelicTensor F n e.toHomeomorph a₁ b₁)
        (pullbackCompactAdelicTensor F n e.toHomeomorph a' b') =
        fun x => b (AdelicGL.infinite F n (e x)) * b'.val (AdelicGL.finite F n (e x)) := by
  let μ₀ := mAd.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map mAd
  obtain ⟨U, hU, c, _, hconv⟩ := adelicTensorConvolutionNormalization F n μ₀ ν a a' b'
  refine ⟨(c : ℂ) • a, CompactFiniteGLTest.subgroupIndicator F n U hU, ?_⟩
  funext x
  change convolutionIntegral mAd
    (adelicTestTensor F n ((c : ℂ) • a) (CompactFiniteGLTest.subgroupIndicator F n U hU) ∘ e)
    (adelicTestTensor F n a' b' ∘ e) x = _
  rw [convolutionIntegral_comp_continuousMulEquiv e]
  change convolutionIntegral μ₀ _ _ (e x) = _
  rw [hconv, hb]

/-- The topological support of a tensor test on `GL_n(𝔸_F)` consists of regular elliptic
elements at a finite place of `s` where the local test is supported on regular elliptic
elements. -/
private theorem tensorTest_regularElliptic
    (b : ∀ a : Langlands.Global.InfinitePlace F, C_c(GL (Fin n) a.Completion, ℂ))
    (s : Finset (Langlands.Global.FinitePlace F))
    (f : ∀ p : s, SchwartzBruhat (FiniteLocalGL F n p)) (v : s)
    (hEll : ∀ g, f v g ≠ 0 → IsRegularElliptic g) :
    ∀ x ∈ tsupport (fun g => test F n s (archimedeanTensorTest F n b) f
        (GeneralLinearGroupPoints.adelicHomeomorph F n g)),
      IsRegularElliptic (FiniteAdelicGL.localProjection F n v.1
        (AdelicGL.finite F n (GeneralLinearGroupPoints.adelicHomeomorph F n x))) := by
  intro x hx
  have hfac := baseTensor_isAdelicFactorization F n s b f
  have hv := (finite_mem_numberFieldLevelPlaces F s v.1).mpr v.2
  have hs := (adelicFactorizationLocalControl F GLn (numberFieldLevelPlaces F s) _ _ _
    hfac).1 (.inr v.1) hv x hx
  let f₀ := TestFunction.pullback (localGLHomeomorph F n (.inr v.1)).toHomeomorph (f v)
  have hf₀ : baseTensorLocalFactors F n s b f (.inr v.1) = (f₀ : _ → ℂ) := by
    funext y
    change baseTensorLocalFactors F n s b f (.inr v.1) y = f v (localGLEquiv F n (.inr v.1) y)
    simp only [baseTensorLocalFactors, tensorLocalFactors, dite_eq_left v.2]
  rw [hf₀, TestFunction.tsupport_eq_support] at hs
  change IsRegularElliptic (finiteComponent F n v.1
    (GeneralLinearGroupPoints.adelicHomeomorph F n x))
  rw [finiteComponent_adelicHomeomorph F n v.1 x]
  exact hEll _ hs

/-- A sum of adelic factorizations with a common tail is an adelic factorization when the
corresponding sum of products of local factors is a product of local factors. -/
private theorem isAdelicFactorization_finsetSum {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : Finset (Place F)} {U : (i : Place F) → Subgroup (PlaceGroupPoints F G i)}
    {Idx : Type*} [Fintype Idx] (c : Idx → ℂ)
    (φloc : Idx → (i : Place F) → PlaceGroupPoints F G i → ℂ)
    (ψloc : (i : Place F) → PlaceGroupPoints F G i → ℂ) (φ : Idx → AdelicGroupPoints F G → ℂ)
    (h : ∀ k, IsAdelicFactorization F T (φloc k) U (φ k))
    (hsum : ∀ x, ∑ k, c k * ∏ i ∈ T, φloc k i (atPlace F G i x) =
      ∏ i ∈ T, ψloc i (atPlace F G i x)) :
    IsAdelicFactorization F T ψloc U (fun x => ∑ k, c k * φ k x) := by
  intro x
  have hk : ∀ k, φ k x = {y : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i y ∈ U i}.indicator
      (fun y => ∏ i ∈ T, φloc k i (atPlace F G i y)) x := fun k => h k x
  change ∑ k, c k * φ k x = _
  simp_rw [hk]
  by_cases hx : x ∈ {y : AdelicGroupPoints F G | ∀ i ∉ T, atPlace F G i y ∈ U i}
  · simp only [Set.indicator_of_mem hx]
    exact hsum x
  · simp only [Set.indicator_of_notMem hx, mul_zero, Finset.sum_const_zero]

section CuspidalRange

variable (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hPD : ParabolicDynamicStatement.{u})
  (hG : IsConnectedReductive G)
  (Z : CommGroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

/-- A convolution whose right factor has vanishing constant terms integrates the right
action into the cuspidal subspace. -/
private theorem convolution_cuspidalRange (f₁ f₂ : C_c(AdelicGroupPoints F G, ℂ))
    (hf : Integrable (convolutionIntegral (Measure.haar : Measure (AdelicGroupPoints F G)) f₁ f₂)
      Measure.haar)
    (hvanish : ∀ (P : ProperRationalParabolic G) (x y : AdelicGroupPoints F G),
      ∫ n, f₂ (x * (n : AdelicGroupPoints F G) * y) ∂properParabolicHaarMeasure F G hPD hG P = 0) :
    ∀ x : Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G Z i),
      haarQuotientL2IntegratedAction F G Z i hi I e hc Measure.haar
        (convolutionIntegral Measure.haar f₁ f₂) hf x ∈
        fullAEL2CuspidalSubmodule F G hPD hG Z i hi I e hc := by
  have hf₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints F G)) :=
    f₁.continuous.integrable_of_hasCompactSupport f₁.hasCompactSupport
  have hf₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints F G)) :=
    f₂.continuous.integrable_of_hasCompactSupport f₂.hasCompactSupport
  obtain ⟨h, hconv⟩ := integratedActionConvolution (AdelicGroupPoints F G)
    (Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G Z i)) Measure.haar
    (haarQuotientL2BoundedRightAction F G Z i hi I e hc)
    (norm_haarQuotientL2BoundedRightAction F G Z i hi I e hc)
    (haarQuotientL2Orbit_aestronglyMeasurable F G Z i hi I e hc Measure.haar) f₁ f₂ hf₁ hf₂
  change haarQuotientL2IntegratedAction F G Z i hi I e hc Measure.haar
      (convolutionIntegral Measure.haar f₁ f₂) hf =
    haarQuotientL2IntegratedAction F G Z i hi I e hc Measure.haar f₁ hf₁ ∘L
      haarQuotientL2IntegratedAction F G Z i hi I e hc Measure.haar f₂ hf₂ at hconv
  intro x
  rw [hconv, ContinuousLinearMap.comp_apply]
  exact haarQuotientL2IntegratedAction_mem_fullAEL2CuspidalSubmodule F G hPD hG Z i hi I e hc
    Measure.haar f₁ hf₁ _ (groupSchemeCuspidalImage F G hPD hG Z i hi I e hc f₂ hf₂ hvanish x)

end CuspidalRange

/-- A tensor test on `GL_n(𝔸_F)`, `0 < n`, whose archimedean factor is a convolution of two
smooth compactly supported kernels and which is a cusp form at a finite place integrates the
right action on `L²` to a trace class operator with image in the cuspidal subspace. -/
private theorem tensorTest_traceClass (hn : 0 < n) (hPD : ParabolicDynamicStatement.{u})
    (hG : IsConnectedReductive GLn)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLn)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F GLn)).IsMulRightInvariant]
    (ν : Measure (InfiniteAdelicGL F n)) [ν.IsHaarMeasure]
    (a a' : ArchimedeanGL.SmoothCompactKernel F n) (b : C_c(InfiniteAdelicGL F n, ℂ))
    (hb : convolutionIntegral ν a.val.val a'.val.val = (b : InfiniteAdelicGL F n → ℂ))
    (s : Finset (Langlands.Global.FinitePlace F))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v)) (v : s)
    (hv : HasVanishingConstantTerms (f v : FiniteLocalGL F n v → ℂ)) :
    ∃ h : Integrable (fun g => test F n s b f (GeneralLinearGroupPoints.adelicHomeomorph F n g))
        (Measure.haar : Measure (AdelicGroupPoints F GLn)),
      IsTraceClass (haarQuotientL2IntegratedAction F GLn T i hi I e hc Measure.haar _ h) ∧
      ∀ x, haarQuotientL2IntegratedAction F GLn T i hi I e hc Measure.haar _ h x ∈
        fullAEL2CuspidalSubmodule F GLn hPD hG T i hi I e hc := by
  let mA : Measure (AdelicGroupPoints F GLn) := Measure.haar
  obtain ⟨a₁, b₁, hconv⟩ := exists_globalizationTensorConvolution F n s
    (GeneralLinearGroupPoints.adelicHomeomorph F n) mA ν a a' b hb f
  let f₁ := pullbackCompactAdelicTensor F n
    (GeneralLinearGroupPoints.adelicHomeomorph F n).toHomeomorph a₁ b₁
  let f₂ := pullbackCompactAdelicTensor F n
    (GeneralLinearGroupPoints.adelicHomeomorph F n).toHomeomorph a'
    (compactFiniteGlobalizationTest F n s f)
  have hHS₁ := generalLinearTensorCuspidalHilbertSchmidt_of_pos F n hn hPD hG T i hi I e hc
    a₁ b₁
  have hHS₂ := generalLinearTensorCuspidalHilbertSchmidt_of_pos F n hn hPD hG T i hi I e hc
    a' (compactFiniteGlobalizationTest F n s f)
  have hrad : ∀ (P : ProperRationalParabolic GLn) (x y : AdelicGroupPoints F GLn),
      ∫ z, f₂ (x * (z : AdelicGroupPoints F GLn) * y)
        ∂properParabolicHaarMeasure F GLn hPD hG P = 0 := by
    intro P x y
    simp only [f₂, pullbackCompactAdelicTensor_apply,
      adelicTestTensor_eq_globalizationTest F n s (kernelTest F n a') a' (fun _ => rfl) f]
    exact globalizationTensorRadicalVanishing F n s _ f v hv hPD hG P x y
  obtain ⟨h, htc⟩ := groupSchemeFullL2TraceClass F GLn hPD hG T i hi I e hc f₁ f₂ hHS₁ hHS₂ hrad
  have hrange := convolution_cuspidalRange F GLn hPD hG T i hi I e hc f₁ f₂ h hrad
  have key : ∃ h : Integrable (convolutionIntegral mA f₁ f₂) mA,
      IsTraceClass (haarQuotientL2IntegratedAction F GLn T i hi I e hc Measure.haar _ h) ∧
      ∀ x, haarQuotientL2IntegratedAction F GLn T i hi I e hc Measure.haar _ h x ∈
        fullAEL2CuspidalSubmodule F GLn hPD hG T i hi I e hc := ⟨h, htc, hrange⟩
  have hEq : convolutionIntegral mA f₁ f₂ =
      fun g => test F n s b f (GeneralLinearGroupPoints.adelicHomeomorph F n g) := hconv
  rw [hEq] at key
  exact key

end Helpers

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
  (bL : ∀ w : Langlands.Global.InfinitePlace L, C_c(GL (Fin m) w.Completion, ℂ))
  (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K (m * l) v))
  {Idx : Type uι} [Fintype Idx] (cU : Idx → ℂ)
  (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s, SchwartzBruhat (FiniteLocalGL L m w))
  (FU : ∀ v : s, SchwartzBruhat (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1))))
  (c : ℝ)

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s

/-- **The trace identity for tensor tests.** Suppose that the tests of
`CyclicInductionLevelTests` at the level `S = ∞ ∪ s` satisfy the trace identity with the
scalar `c`. Let `φ` be the tensor on `GL_{ml}(𝔸_K)` of archimedean tests `bK` and local tests
`fK` at the places of `s`, and let `f = ∑ₖ cU k · fₖ` with `fₖ` the tensor on `GL_m(𝔸_L)` of
archimedean tests `bL` and local tests `fL k` at the places of `L` above `s`. Assume:
the archimedean tensors are convolutions `aK * aK'` and `aL * aL'` of smooth compactly
supported kernels for Haar measures `νK`, `νL`; at each infinite place `a` of `K` the test
`bK a` matches the product of the tests `bL w` at the places `w` above `a`; at each place `v`
of `s` the products over the places above `v` of the local tests of `fL k`, summed with the
coefficients `cU k`, form the function `FU v` of the local points of `GL_m(K_v ⊗_K L)`, and
`fK v` matches `FU v`; at one place `v₀` of `s` the functions `fK v₀` and `FU v₀` are
supported on regular semisimple elements; `fK` is a cusp form at one place of `s` and every
`fL k` is a cusp form at one common place above `s`; `fK` is supported on regular elliptic
elements at one place of `s` and every `fL k` at one common place above `s`.
Then every `R_H(fₖ)` and `R_G(φ)` is trace class with image in the cuspidal subspace, and
`tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`. -/
def CyclicInductionTensorTraceComparisonStatement : Prop :=
  CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG iG hiG IG eG hcG ω
      μG μH Δ (numberFieldLevelPlaces K s)
      (CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG eG hcG M c) →
  0 < m → 0 < l →
  ∀ (νK : Measure (InfiniteAdelicGL K (m * l))) (νL : Measure (InfiniteAdelicGL L m)),
    νK.IsHaarMeasure → νL.IsHaarMeasure →
  ∀ (aK aK' : ArchimedeanGL.SmoothCompactKernel K (m * l))
    (aL aL' : ArchimedeanGL.SmoothCompactKernel L m),
    convolutionIntegral νK aK.val.val aK'.val.val =
      (archimedeanTensorTest K (m * l) bK : InfiniteAdelicGL K (m * l) → ℂ) →
    convolutionIntegral νL aL.val.val aL'.val.val =
      (archimedeanTensorTest L m bL : InfiniteAdelicGL L m → ℂ) →
    (∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a)
        (fun x => ∏ w : InfinitePlacesAbove L a, bL w.1 (infiniteWeilMatrixCoordinates K L a m x w))) →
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
  let φ : AdelicGroupPoints K Gₘₗ → ℂ := fun g =>
    test K (m * l) s (archimedeanTensorTest K (m * l) bK) fK
      (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g)
  let f : Idx → AdelicGroupPoints L Hₘ → ℂ := fun k g =>
    test L m SU (archimedeanTensorTest L m bL) (fL k)
      (GeneralLinearGroupPoints.adelicHomeomorph L m g)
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

set_option maxHeartbeats 3200000 in
theorem cyclicInductionTensorTraceComparison :
    CyclicInductionTensorTraceComparisonStatement K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG
      TG iG hiG IG eG hcG ω μG μH Δ M s bK bL fK cU fL FU c := by
  classical
  intro hS hm hl νK νL hνK hνL aK aK' aL aL' hKconv hLconv hArch hSum hFin hv₀ hcK hcL heK heL
    φ f
  obtain ⟨vc, hvc⟩ := hcK
  obtain ⟨wc, hwc⟩ := hcL
  obtain ⟨ve, hve⟩ := heK
  obtain ⟨we, hwe⟩ := heL
  obtain ⟨v₀, hv₀K, hv₀L⟩ := hv₀
  refine ⟨fun k => tensorTest_traceClass L m hm hPDL hH TH iH hiH IH eH hcH νL aL aL' _ hLconv
    SU (fL k) wc (hwc k), tensorTest_traceClass K (m * l) (Nat.mul_pos hm hl) hPDK hG TG iG hiG
    IG eG hcG νK aK aK' _ hKconv s fK vc hvc, ?_⟩
  -- The local functions at the places of the level.
  let φloc := baseMatrixTensorFactors K (m * l) s bK fK
  let FUw : ∀ v : s, PlaceGroupPoints K Wₘ (.inr v.1) → ℂ := fun v y =>
    FU v (localPointsEquiv K L m (.inr v.1) y)
  let flocW := tensorLocalFactors K Wₘ s (localIntegralFamily K L m)
    (weilInfiniteTensorLocal K L m bL) FUw
  let floc : (i : Place K) → GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ :=
    fun i => flocW i ∘ (localPointsEquiv K L m i).symm
  have hflocInf (a : Langlands.Global.InfinitePlace K) :
      floc (.inl a) = weilMatrixTensorFactors K L m s bL 0 (.inl a) := rfl
  have hflocFin (v : Langlands.Global.FinitePlace K) (hv : v ∈ s) :
      floc (.inr v) = FU ⟨v, hv⟩ := by
    funext y
    simp [floc, flocW, FUw, tensorLocalFactors, hv]
  have hφc : ∀ i ∈ numberFieldLevelPlaces K s,
      Continuous (φloc i) ∧ HasCompactSupport (φloc i) := fun i hi =>
    (baseChangeLocalTensorTest K L (m * l) s bK fK 0 0 i hi).1
  have hfc : ∀ i ∈ numberFieldLevelPlaces K s,
      Continuous (floc i) ∧ HasCompactSupport (floc i) := by
    intro i hi
    cases i with
    | inl a =>
      rw [hflocInf a]
      exact (baseChangeLocalTensorTest K L m s 0 0 bL 0 (.inl a) hi).2
    | inr v =>
      have hv : v ∈ s := (finite_mem_numberFieldLevelPlaces K s v).mp hi
      rw [hflocFin v hv]
      exact ⟨(FU ⟨v, hv⟩).continuous, (FU ⟨v, hv⟩).hasCompactSupport⟩
  have hmatch : ∀ i ∈ numberFieldLevelPlaces K s,
      AreWeightedTransferMatching emb[i] ωloc[i] (Δ i) (μG i) (μH i) (φloc i) (floc i) := by
    intro i hi
    cases i with
    | inl a =>
      have h1 : φloc (.inl a) = bK a := baseMatrixTensorFactors_infinite K (m * l) s bK fK a
      have h2 : floc (.inl a) = fun x => ∏ w : InfinitePlacesAbove L a,
          bL w.1 (infiniteWeilMatrixCoordinates K L a m x w) :=
        (hflocInf a).trans (weilMatrixTensorFactors_infinite K L m s bL 0 a)
      rw [h1, h2]
      exact hArch a
    | inr v =>
      have hv : v ∈ s := (finite_mem_numberFieldLevelPlaces K s v).mp hi
      have h1 : φloc (.inr v) = fK ⟨v, hv⟩ :=
        baseMatrixTensorFactors_finite K (m * l) s bK fK ⟨v, hv⟩
      rw [h1, hflocFin v hv]
      exact hFin ⟨v, hv⟩
  have hv₀S : (Sum.inr v₀.1 : Place K) ∈ numberFieldLevelPlaces K s :=
    (finite_mem_numberFieldLevelPlaces K s v₀.1).mpr v₀.2
  have hsuppG : ∀ g, φloc (.inr v₀.1) g ≠ 0 → IsRegularSemisimple g := by
    rw [show φloc (.inr v₀.1) = fK v₀ from baseMatrixTensorFactors_finite K (m * l) s bK fK v₀]
    exact hv₀K
  have hsuppH : ∀ h, floc (.inr v₀.1) h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h) := by
    rw [hflocFin v₀.1 v₀.2]
    exact hv₀L
  -- The lower convolution.
  let mG : Measure (AdelicGroupPoints K Gₘₗ) := Measure.haar
  obtain ⟨aK₁, bK₁, hφconv⟩ := exists_globalizationTensorConvolution K (m * l) s
    (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)) mG νK aK aK' _ hKconv fK
  let φ₁ := pullbackCompactAdelicTensor K (m * l)
    (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).toHomeomorph aK₁ bK₁
  let φ₂ := pullbackCompactAdelicTensor K (m * l)
    (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).toHomeomorph aK'
    (compactFiniteGlobalizationTest K (m * l) s fK)
  have hφconv' : convolutionIntegral mG φ₁ φ₂ = φ := hφconv
  -- The upper convolution.
  let mH : Measure (AdelicGroupPoints L Hₘ) := Measure.haar
  let bU := finiteTestSum L m cU fun k => compactFiniteGlobalizationTest L m SU (fL k)
  obtain ⟨aL₁, bL₁, hconvU⟩ := exists_tensorConvolution L m
    (GeneralLinearGroupPoints.adelicHomeomorph L m) mH νL aL aL' _ hLconv bU
  let f₁ := pullbackCompactAdelicTensor L m
    (GeneralLinearGroupPoints.adelicHomeomorph L m).toHomeomorph aL₁ bL₁
  let f₂ := pullbackCompactAdelicTensor L m
    (GeneralLinearGroupPoints.adelicHomeomorph L m).toHomeomorph aL' bU
  have hfconv : convolutionIntegral mH f₁ f₂ = fun g => ∑ k, cU k * f k g := by
    refine hconvU.trans ?_
    funext g
    simp only [f, bU, test_eq_mul, finiteTestSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- Hilbert–Schmidt factors.
  have hHS₁ := generalLinearTensorCuspidalHilbertSchmidt_of_pos L m hm hPDL hH TH iH hiH IH eH
    hcH aL₁ bL₁
  have hHS₂ := generalLinearTensorCuspidalHilbertSchmidt_of_pos L m hm hPDL hH TH iH hiH IH eH
    hcH aL' bU
  have hGS₁ := generalLinearTensorCuspidalHilbertSchmidt_of_pos K (m * l) (Nat.mul_pos hm hl)
    hPDK hG TG iG hiG IG eG hcG aK₁ bK₁
  have hGS₂ := generalLinearTensorCuspidalHilbertSchmidt_of_pos K (m * l) (Nat.mul_pos hm hl)
    hPDK hG TG iG hiG IG eG hcG aK' (compactFiniteGlobalizationTest K (m * l) s fK)
  -- Cuspidal right factors.
  have hφP : ∀ (P : ProperRationalParabolic Gₘₗ) (x y : AdelicGroupPoints K Gₘₗ),
      ∫ z, φ₂ (x * (z : AdelicGroupPoints K Gₘₗ) * y)
        ∂properParabolicHaarMeasure K Gₘₗ hPDK hG P = 0 := by
    intro P x y
    simp only [φ₂, pullbackCompactAdelicTensor_apply,
      adelicTestTensor_eq_globalizationTest K (m * l) s (kernelTest K (m * l) aK') aK'
        (fun _ => rfl) fK]
    exact globalizationTensorRadicalVanishing K (m * l) s _ fK vc hvc hPDK hG P x y
  have hfP : ∀ (P : ProperRationalParabolic Hₘ) (x y : AdelicGroupPoints L Hₘ),
      ∫ z, f₂ (x * (z : AdelicGroupPoints L Hₘ) * y)
        ∂properParabolicHaarMeasure L Hₘ hPDL hH P = 0 := by
    intro P x y
    have hloc : ∀ x y : AdelicGL L m, HasVanishingConstantTerms
        (fun g : GeneralLinear m (FiniteCompletion L wc.1) => adelicTestTensor L m aL' bU
          (x * AdelicGL.ofFinite L m (FiniteAdelicGL.localInclusion L m wc.1 g) * y)) := by
      intro x y
      have h : (fun g : GeneralLinear m (FiniteCompletion L wc.1) => adelicTestTensor L m aL' bU
          (x * AdelicGL.ofFinite L m (FiniteAdelicGL.localInclusion L m wc.1 g) * y)) =
          fun g => ∑ k ∈ Finset.univ, cU k * test L m SU (kernelTest L m aL') (fL k)
            (x * includeFinite L m wc g * y) := by
        funext g
        refine (adelicTestTensor_finiteTestSum L m aL' cU
          (fun k => compactFiniteGlobalizationTest L m SU (fL k)) _).trans ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [adelicTestTensor_eq_globalizationTest L m SU (kernelTest L m aL') aL'
          (fun _ => rfl) (fL k)]
        rfl
      rw [h]
      exact hasVanishingConstantTerms_sum _ _ fun k _ =>
        (hasVanishingConstantTerms_globalizationTensor L m SU (kernelTest L m aL') (fL k) wc
          (hwc k) x y).const_mul (cU k)
    have hv := generalLinearCuspFormLocalVanishing L m wc.1 _ hloc
    exact generalLinearRadicalIntegralVanishing L m hPDL hH wc.1 _
      (CompactSmoothAdelicGLTest.continuous L m (.tensor L m aL' bU))
      (CompactSmoothAdelicGLTest.hasCompactSupport L m (.tensor L m aL' bU)) hv P x y
  -- Regular elliptic supports.
  have hfEll : ∀ g ∈ tsupport (convolutionIntegral mH f₁ f₂),
      IsRegularElliptic (FiniteAdelicGL.localProjection L m we.1
        (AdelicGL.finite L m (GeneralLinearGroupPoints.adelicHomeomorph L m g))) := by
    intro g hg
    rw [hfconv] at hg
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (tsupport_finsetSum_subset cU f hg)
    exact tensorTest_regularElliptic L m bL SU (fL k) we (hwe k) g hk
  have hφEll : ∀ g ∈ tsupport (convolutionIntegral mG φ₁ φ₂),
      IsRegularElliptic (FiniteAdelicGL.localProjection K (m * l) ve.1
        (AdelicGL.finite K (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g))) := by
    intro g hg
    rw [hφconv'] at hg
    exact tensorTest_regularElliptic K (m * l) bK s fK ve hve g hg
  -- Factorizations.
  have hφfac : IsAdelicFactorization K (numberFieldLevelPlaces K s)
      (fun i p => φloc i (localGLEquiv K (m * l) i p)) (glIntegralFamily K (m * l))
      (convolutionIntegral mG φ₁ φ₂) := by
    rw [hφconv']
    simpa only [φloc, baseMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply]
      using baseTensor_isAdelicFactorization K (m * l) s bK fK
  have hWfin (g : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L m w)) (v : s)
      (y : PlaceGroupPoints K Wₘ (.inr v.1)) :
      weilTensorLocalFactors K L m s bL g (.inr v.1) y =
        finiteWeilLocalTensorTest K L m s g v (localPointsEquiv K L m (.inr v.1) y) := by
    simpa only [weilMatrixTensorFactors, Function.comp_apply, MulEquiv.symm_apply_apply] using
      congrFun (weilMatrixTensorFactors_finite K L m s bL g v) (localPointsEquiv K L m (.inr v.1) y)
  have hFfac : IsAdelicFactorization K (numberFieldLevelPlaces K s)
      (fun i p => floc i (localPointsEquiv K L m i p)) (localIntegralFamily K L m)
      (fun g => convolutionIntegral mH f₁ f₂ (ΦH g)) := by
    rw [hfconv]
    refine isAdelicFactorization_finsetSum K cU (fun k => weilTensorLocalFactors K L m s bL (fL k))
      _ (fun k g => f k (ΦH g)) (fun k => weilTensor_isAdelicFactorization K L m s bL (fL k)) ?_
    intro x
    let X : ∀ v : s, GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v.1)) := fun v =>
      localPointsEquiv K L m (.inr v.1) (atPlace K Wₘ (.inr v.1) x)
    have hA (k : Idx) : ∏ a : Langlands.Global.InfinitePlace K,
        weilTensorLocalFactors K L m s bL (fL k) (.inl a) (atPlace K Wₘ (.inl a) x) =
        ∏ a : Langlands.Global.InfinitePlace K,
          floc (.inl a) (localPointsEquiv K L m (.inl a) (atPlace K Wₘ (.inl a) x)) :=
      Finset.prod_congr rfl fun a _ => by
        simp [floc, flocW, weilTensorLocalFactors, tensorLocalFactors]
    have hB (k : Idx) : ∏ v ∈ s,
        weilTensorLocalFactors K L m s bL (fL k) (.inr v) (atPlace K Wₘ (.inr v) x) =
        ∏ v : s, finiteWeilLocalTensorTest K L m s (fL k) v (X v) := by
      rw [← Finset.prod_attach s, Finset.univ_eq_attach]
      exact Finset.prod_congr rfl fun v _ => hWfin (fL k) v _
    have hC : ∏ v ∈ s, floc (.inr v) (localPointsEquiv K L m (.inr v) (atPlace K Wₘ (.inr v) x)) =
        ∏ v : s, FU v (X v) := by
      rw [← Finset.prod_attach s, Finset.univ_eq_attach]
      exact Finset.prod_congr rfl fun v _ => by rw [hflocFin v.1 v.2]
    simp only [numberFieldLevelPlaces, Finset.prod_disjSum, hA, hB]
    rw [hC, ← hSum X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- The vanishing on nonregular rational orbits.
  have hZero : ∀ r ∈ rationalNormOneSubgroup L Hₘ, ∀ r' : GL (Fin m) L,
      GeneralLinearGroupPoints.adelicHomeomorph L m (r : AdelicGroupPoints L Hₘ) =
        AdelicGL.rational L m r' →
      ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
      ∀ x : normOneSubgroup L Hₘ, (∫ a, convolutionIntegral mH f₁ f₂
        (positivePointMap L Hₘ TH iH a * (x⁻¹ * r * x : normOneSubgroup L Hₘ))
          ∂normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH) = 0 := by
    intro r _ r' hrr hnr x
    have hFfac' : IsAdelicFactorization K (numberFieldLevelPlaces K s)
        (fun i => floc i ∘ localPointsHomeomorph K L m i) (localIntegralFamily K L m)
        (convolutionIntegral mH f₁ f₂ ∘ weilAdelicComparison K L m) := hFfac
    exact inductionAverage_zero_on_nonregular_orbit K L m hv₀S b TH iH hiH IH eH hcH TG iG hiG
      IG eG hcG hm _ (convolutionIntegral mH f₁ f₂) floc hFfac' hsuppH r.val x.val r' hrr hnr
  have key := hS φloc floc hφc hfc hmatch ⟨v₀.1, hv₀S, hsuppG, hsuppH⟩ f₁ f₂ hHS₁ hHS₂ hfP
    we.1 hfEll φ₁ φ₂ hGS₁ hGS₂ hφP ve.1 hφEll hφfac hFfac hZero
  change CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG eG hcG M c
    (convolutionIntegral mH f₁ f₂) (convolutionIntegral mG φ₁ φ₂) at key
  rw [hfconv, hφconv'] at key
  exact key

end Tensor

end Langlands.TraceFormula
