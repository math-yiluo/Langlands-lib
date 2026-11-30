import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.TraceFormula.AdelicFactorizationTopology
import Langlands.TraceFormula.GeneralLinearBaseChangeFullMatching
import Langlands.TraceFormula.PositivePowerMeasure

/-! # Positive-center averages of matching adelic tests -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map
  subgroupSecondCountable' subgroupBorelSpace'

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {l n : ℕ} {S : Finset (Place K)}
  (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (iG : T₀.toGrp ⟶ GLₙ) (iW : T₀.toGrp ⟶ Wₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (hiW : Function.Injective (characterRestrict iW)) [(characterRestrict iW).range.FiniteIndex]
  (I : Type u) [Fintype I] (e₀ : T₀.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hcG : IsCentral iG) (hcW : IsCentral iW) (hu : iW = iG ≫ AffineWeil.unit K L GLₙ)

set_option hygiene false in
local notation "A" => intrinsicSubgroup K T₀
set_option hygiene false in
local notation "HW" => normOneSubgroup K Wₙ
set_option hygiene false in
local notation "HG" => normOneSubgroup K GLₙ
set_option hygiene false in
local notation "τ" => unitGaloisAut K L GLₙ σ
set_option hygiene false in
local notation "θ" => (normOneAut K τ).toMonoidHom
set_option hygiene false in
local notation "Θ" => (adelicAut K τ).toMonoidHom
set_option hygiene false in
local notation "θG" => MonoidHom.id HG
set_option hygiene false in
local notation "ΘG" => MonoidHom.id (AdelicGroupPoints K GLₙ)
set_option hygiene false in
local notation "DW" => normOneDecompositionMulEquiv K Wₙ T₀ iW hiW I e₀ hcW
set_option hygiene false in
local notation "DG" => normOneDecompositionMulEquiv K GLₙ T₀ iG hiG I e₀ hcG
set_option hygiene false in
local notation "αW" => normalizedPositiveHaarMeasure K Wₙ T₀ iW hiW I e₀ hcW
set_option hygiene false in
local notation "αG" => normalizedPositiveHaarMeasure K GLₙ T₀ iG hiG I e₀ hcG

section Translation

variable (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
  (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)
  (φ : AdelicGroupPoints K Wₙ → ℂ) (f : AdelicGroupPoints K GLₙ → ℂ)
  (φS : ∀ i, GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
  (fS : ∀ i, GeneralLinear n (placeCompletion K i) → ℂ)

set_option maxHeartbeats 1500000 in
include hcG hu in
/-- Positive translation by `a` on the Weil restriction and by `a ^ l` on the base group
preserves concordance at `S` and the unit factors outside `S`. -/
theorem exists_positiveTranslate_localFactors
    (hT : IsSplitTorus T₀.toGrp) (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localPointsHomeomorph K L n i)
      (localIntegralFamily K L n) φ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localGLHomeomorph K n i)
      (glIntegralFamily K n) f)
    (hconc : ∀ i ∈ S, AreConcordant (localGalois K L σ i) l
      (NF.coordinateMeasure (localGLHomeomorph K n i))
      (NE.coordinateMeasure (localPointsHomeomorph K L n i)) (φS i) (fS i))
    (a : A) :
    ∃ (φa : ∀ i, GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
      (fa : ∀ i, GeneralLinear n (placeCompletion K i) → ℂ),
      IsAdelicFactorization K S (fun i => φa i ∘ localPointsHomeomorph K L n i)
        (localIntegralFamily K L n) (fun x => φ (positivePointMap K Wₙ T₀ iW a * x)) ∧
      IsAdelicFactorization K S (fun i => fa i ∘ localGLHomeomorph K n i)
        (glIntegralFamily K n) (fun x => f (positivePointMap K GLₙ T₀ iG (a ^ l) * x)) ∧
      ∀ i ∈ S, AreConcordant (localGalois K L σ i) l
        (NF.coordinateMeasure (localGLHomeomorph K n i))
        (NE.coordinateMeasure (localPointsHomeomorph K L n i)) (φa i) (fa i) := by
  let pW := positivePointMap K Wₙ T₀ iW a
  let pG := positivePointMap K GLₙ T₀ iG (a ^ l)
  let zW (i : Place K) := localPointsHomeomorph K L n i (atPlace K Wₙ i pW)
  let zG (i : Place K) := localGLHomeomorph K n i (atPlace K GLₙ i pG)
  refine ⟨fun i x => φS i (zW i * x), fun i x => fS i (zG i * x), ?_, ?_, ?_⟩
  · refine IsAdelicFactorization.mul_left K S _ hφ ?_ ?_
    · intro i hi
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v => exact atPlace_positivePointMap_finite K T₀ iW hT v a
    · intro i _ x
      change φS i (zW i * localPointsHomeomorph K L n i x) =
        φS i (localPointsHomeomorph K L n i (atPlace K Wₙ i pW * x))
      rw [map_mul]
  · refine IsAdelicFactorization.mul_left K S _ hf ?_ ?_
    · intro i hi
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v => exact atPlace_positivePointMap_finite K T₀ iG hT v (a ^ l)
    · intro i _ x
      change fS i (zG i * localGLHomeomorph K n i x) =
        fS i (localGLHomeomorph K n i (atPlace K GLₙ i pG * x))
      rw [map_mul]
  · intro i hi
    obtain ⟨z, hz⟩ := exists_scalar_atPlace_positivePointMap K n T₀ iG hcG i a
    have hW : zW i = baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
        (GeneralLinear.scalar z) := by
      change localPointsEquiv K L n i (atPlace K Wₙ i (positivePointMap K Wₙ T₀ iW a)) = _
      rw [hu, localPointsEquiv_atPlace_positivePointMap, hz]
    have hG : zG i = GeneralLinear.scalar (z ^ l) := by
      change localGLEquiv K n i (atPlace K GLₙ i (positivePointMap K GLₙ T₀ iG (a ^ l))) = _
      rw [map_pow, map_pow, map_pow, hz, map_pow]
    change AreConcordant (localGalois K L σ i) l _ _ (fun x => φS i (zW i * x))
      (fun x => fS i (zG i * x))
    rw [hW, hG]
    exact (hconc i hi).scalar_translate z

end Translation

section Matching

variable {r : HW} {q : HG} {y : GL (Fin n) L}
  [(Measure.haar : Measure HW).IsMulRightInvariant] [(Measure.haar : Measure HG).IsMulRightInvariant]

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 180000 in
include hu in
/-- The normalized positive averages match at a rational norm pair, with the ratio of the
adelic Haar factors multiplied by the Jacobian of the `l`-th power map. -/
theorem averagedOrbitalIntegral_matching
    (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (h : AdelicNormPairLocalData K L σ l n r.val q.val y)
    {R₀ : GL (Fin n) L} {Q₀ : GL (Fin n) K}
    (hr : weilAdelicMap K L n r.val = AdelicGL.rational L n R₀)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K n q.val = AdelicGL.rational K n Q₀)
    (hsep : IsRegularSemisimple Q₀)
    (hOrbW : IsClosed (Set.range fun x : HW => twistedConj θ x r))
    (hOrbG : IsClosed (Set.range fun x : HG => twistedConj θG x q))
    (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
    (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)
    (φ : AdelicGroupPoints K Wₙ → ℂ) (f : AdelicGroupPoints K GLₙ → ℂ)
    (hφc : Continuous φ) (hφcs : HasCompactSupport φ)
    (hfc : Continuous f) (hfcs : HasCompactSupport f)
    (φS : ∀ i, GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
    (fS : ∀ i, GeneralLinear n (placeCompletion K i) → ℂ)
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localPointsHomeomorph K L n i)
      (localIntegralFamily K L n) φ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localGLHomeomorph K n i)
      (glIntegralFamily K n) f)
    (hconc : ∀ i ∈ S, AreConcordant (localGalois K L σ i) l
      (NF.coordinateMeasure (localGLHomeomorph K n i))
      (NE.coordinateMeasure (localPointsHomeomorph K L n i)) (φS i) (fS i))
    (hunit : ∀ (v : Langlands.Global.FinitePlace K), Sum.inr v ∉ S →
      AreConcordant (localGalois K L σ (.inr v)) l
        (NF.coordinateMeasure (localGLHomeomorph K n (.inr v)))
        (NE.coordinateMeasure (localPointsHomeomorph K L n (.inr v)))
        (weilUnitTest K L n v) (glUnitTest K n v))
    (e : twistedCentralizer θ r ≃* twistedCentralizer θG q)
    (he : ∀ x : twistedCentralizer θ r,
      glAdelicMap K L n (e x).val.val =
        (AdelicGL.rational L n y)⁻¹ * weilAdelicMap K L n x.val.val * AdelicGL.rational L n y)
    (μr : Measure (twistedCentralizer θ r))
    [μr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μr] [μr.IsOpenPosMeasure]
    (νr : Measure (LeftQuotient (twistedCentralizer θ r)))
    (hνr : IsCompatible (twistedCentralizer θ r) Measure.haar μr νr)
    (μq : Measure (twistedCentralizer θG q)) [μq.IsMulRightInvariant]
    (νq : Measure (LeftQuotient (twistedCentralizer θG q)))
    (hμ : Measure.map e μr = μq)
    (hνq : IsCompatible (twistedCentralizer θG q) Measure.haar μq νq) :
    twistedOrbitalIntegral θ r νr (fun x => ∫ a, φ (positivePointMap K Wₙ T₀ iW a * x) ∂αW) =
      (((NE.scalar : ℝ) / (NF.scalar : ℝ) * ((l : ℝ) ^ Fintype.card I)⁻¹ : ℝ) : ℂ) *
        orbitalIntegral q νq (fun x => ∫ a, f (positivePointMap K GLₙ T₀ iG a * x) ∂αG) := by
  let : IsTopologicalGroup A := positiveIsTopologicalGroup K T₀ I e₀
  let : LocallyCompactSpace A := positiveLocallyCompactSpace K T₀ I e₀
  let : SecondCountableTopology A := positiveSecondCountableTopology K T₀ I e₀
  let : (αW).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure K Wₙ T₀ iW hiW I e₀ hcW
  let : (αG).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure K GLₙ T₀ iG hiG I e₀ hcG
  let : SigmaFinite αW := normalizedPositiveHaarMeasure_sigmaFinite K Wₙ T₀ iW hiW I e₀ hcW
  let : SigmaFinite αG := normalizedPositiveHaarMeasure_sigmaFinite K GLₙ T₀ iG hiG I e₀ hcG
  let : (αW).IsMulRightInvariant :=
    normalizedPositiveHaarMeasure_isMulRightInvariant K Wₙ T₀ iW hiW I e₀ hcW
  let : (αG).IsMulRightInvariant :=
    normalizedPositiveHaarMeasure_isMulRightInvariant K GLₙ T₀ iG hiG I e₀ hcG
  let : (Measure.haar : Measure (AdelicGroupPoints K Wₙ)).IsMulRightInvariant :=
    ambientHaar_isMulRightInvariant K Wₙ T₀ iW hiW I e₀ hcW
  let : (Measure.haar : Measure (AdelicGroupPoints K GLₙ)).IsMulRightInvariant :=
    ambientHaar_isMulRightInvariant K GLₙ T₀ iG hiG I e₀ hcG
  let s := Measure.haarScalarFactor αW αG
  have hs : αW = s • αG := Measure.isMulLeftInvariant_eq_smul _ _
  have hθc : Continuous θ := (normOneAut K τ).continuous
  have hCr := isClosed_twistedCentralizer θ hθc r
  have hCq := isClosed_twistedCentralizer θG continuous_id q
  let : SigmaCompactSpace (twistedCentralizer θ r) := hCr.sigmaCompactSpace
  let : SigmaCompactSpace (twistedCentralizer θG q) := hCq.sigmaCompactSpace
  let : SigmaFinite μr := SigmaFinite.of_isFiniteMeasureOnCompacts μr
  obtain ⟨hec, hec'⟩ := normOneCentralizerEquiv_continuous e he
  let ec : twistedCentralizer θ r ≃ₜ* twistedCentralizer θG q := ⟨e, hec, hec'⟩
  have hμe : Measure.map ec μr = μq := hμ
  have : IsFiniteMeasureOnCompacts μq := by
    rw [← hμe]
    exact IsFiniteMeasureOnCompacts.map μr ec.toHomeomorph
  have : μq.IsOpenPosMeasure := by
    rw [← hμe]
    exact ec.continuous.isOpenPosMeasure_map ec.surjective
  let : SigmaFinite μq := SigmaFinite.of_isFiniteMeasureOnCompacts μq
  let : LocallyCompactSpace (LeftQuotient (twistedCentralizer θ r)) := leftQuotient_locallyCompactSpace _
  let : LocallyCompactSpace (LeftQuotient (twistedCentralizer θG q)) := leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient (twistedCentralizer θ r)) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  let : SecondCountableTopology (LeftQuotient (twistedCentralizer θG q)) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  have : νr.Regular := hνr.regular
  have : νq.Regular := hνq.regular
  have hDW (a : A) (x : HW) : Θ (DW (a, x)) = DW (a, θ x) :=
    adelicAut_unitGaloisAut_normOneDecomposition K L GLₙ σ T₀ iG iW hiW I e₀ hcW hu (a, x)
  have hDG (a : A) (x : HG) : ΘG (DG (a, x)) = DG (a, θG x) := rfl
  have hrD := (normOneDecompositionMulEquiv_one_left T₀ I e₀ iW hiW hcW r).symm
  have hqD := (normOneDecompositionMulEquiv_one_left T₀ I e₀ iG hiG hcG q).symm
  let MW := fullFactorCentralizerMeasure DW Θ θ hDW r r.val hrD αW μr
  let MG := fullFactorCentralizerMeasure DG ΘG θG hDG q q.val hqD αG μq
  let νW := Measure.map (fullFactorOrbitQuotient DW Θ θ hDW r r.val hrD) νr
  let νG := Measure.map (fullFactorOrbitQuotient DG ΘG θG hDG q q.val hqD) νq
  have hW := isCompatible_fullFactor DW Θ θ hDW r r.val hrD hCr αW Measure.haar μr νr hνr
  have hG := isCompatible_fullFactor DG ΘG θG hDG q q.val hqD hCq αG Measure.haar μq νq hνq
  change IsCompatible (twistedCentralizer Θ r.val)
    (Measure.map (normOneDecomposition K Wₙ T₀ iW hiW I e₀) ((αW).prod Measure.haar)) MW νW at hW
  change IsCompatible (twistedCentralizer ΘG q.val)
    (Measure.map (normOneDecomposition K GLₙ T₀ iG hiG I e₀) ((αG).prod Measure.haar)) MG νG at hG
  rw [map_normalizedPositiveHaarMeasure_prod K Wₙ T₀ iW hiW I e₀ hcW] at hW
  rw [map_normalizedPositiveHaarMeasure_prod K GLₙ T₀ iG hiG I e₀ hcG] at hG
  let E := fullNormCentralizerEquiv T₀ iG iW hiG hiW I e₀ hcG hcW hu ec
  have hE := fullNormCentralizerEquiv_atPlace T₀ iG iW hiG hiW I e₀ hcG hcW hu hloc h ec he
  have hM : Measure.map E MW = s • MG :=
    map_fullNormCentralizerEquiv T₀ iG iW hiG hiW I e₀ hcG hcW hu ec μr μq hμe s hs
  obtain ⟨T, hST, ht, hy⟩ := exists_goodPlaces_coset h NE NF hloc hS hr hq hsep hunit
  let OW (a : A) := twistedOrbitalIntegral θ r νr (fun x => φ (DW (a, x)))
  let OG (a : A) := twistedOrbitalIntegral θG q νq (fun x => f (DG (a, x)))
  have hpoint (a : A) : ((s * NF.scalar : ℝ≥0) : ℂ) * OW a = (NE.scalar : ℂ) * OG (a ^ l) := by
    let φa := fun x => φ (positivePointMap K Wₙ T₀ iW a * x)
    let fa := fun x => f (positivePointMap K GLₙ T₀ iG (a ^ l) * x)
    have hT : IsSplitTorus T₀.toGrp := ⟨I, inferInstance, ⟨e₀⟩⟩
    obtain ⟨φaS, faS, hφa, hfa, hconca⟩ :=
      exists_positiveTranslate_localFactors T₀ iG iW hcG hu NE NF φ f φS fS hT hS hφ hf hconc a
    have hm := fullOrbitalIntegral_matching h NE NF T hST hS ht hy E hE MW MG s hM νW hW νG hG
      φa fa φaS faS hφa hfa hconca hunit
    have hWslice : twistedOrbitalIntegral Θ r.val νW φa = OW a := by
      rw [twistedOrbitalIntegral_fullFactor DW Θ θ hDW r r.val hrD νr φa]
      change twistedOrbitalIntegral θ r νr (fun x => φa (DW (1, x))) = OW a
      simp only [φa, OW, normOneDecompositionMulEquiv_apply, map_one, one_mul]
    have hGslice : twistedOrbitalIntegral ΘG q.val νG fa = OG (a ^ l) := by
      rw [twistedOrbitalIntegral_fullFactor DG ΘG θG hDG q q.val hqD νq fa]
      change twistedOrbitalIntegral θG q νq (fun x => fa (DG (1, x))) = OG (a ^ l)
      simp only [fa, OG, normOneDecompositionMulEquiv_apply, map_one, one_mul]
    rw [hWslice, hGslice] at hm
    exact hm
  have hWintegral := twistedOrbitalIntegral_average_fullFactor DW θ r hθc hOrbW αW νr φ hφc hφcs
  have hGintegral :=
    twistedOrbitalIntegral_average_fullFactor DG θG q continuous_id hOrbG αG νq f hfc hfcs
  change twistedOrbitalIntegral θ r νr (fun x => ∫ a, φ (DW (a, x)) ∂αW) =
    _ * twistedOrbitalIntegral θG q νq (fun x => ∫ a, f (DG (a, x)) ∂αG)
  rw [hWintegral, hGintegral]
  change (∫ a, OW a ∂αW) = _ * ∫ a, OG a ∂αG
  have hint : (((s * NF.scalar : ℝ≥0) : ℂ) * ∫ a, OW a ∂αG) =
      (NE.scalar : ℂ) * ∫ a, OG (a ^ l) ∂αG := by
    simp only [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
  have hJ := integral_comp_pow_haar (positiveLogCoordinateEquiv K T₀ I e₀) h.cyclic.pos.ne' αG OG
  have hkG : (NF.scalar : ℂ) ≠ 0 := by exact_mod_cast NF.scalar_pos.ne'
  apply mul_left_cancel₀ hkG
  calc
    _ = ((s * NF.scalar : ℝ≥0) : ℂ) * ∫ a, OW a ∂αG := by
      rw [hs, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      push_cast
      ring
    _ = (NE.scalar : ℂ) * ∫ a, OG (a ^ l) ∂αG := hint
    _ = _ := by
      rw [hJ, Complex.real_smul]
      push_cast
      field_simp

end Matching
end Langlands.TraceFormula
