import Langlands.TraceFormula.GeneralLinearBaseChangeAverageMatching
import Langlands.TraceFormula.GeneralLinearLocalGlobalNormStatement
import Langlands.TraceFormula.AdelicOffNormAtPlace

/-! # Vanishing off the rational norm image for the averaged adelic test -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map
  subgroupSecondCountable' subgroupBorelSpace'

set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {l n : ℕ} {S : Finset (Place K)}
  (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (iG : T₀.toGrp ⟶ GLₙ) (iW : T₀.toGrp ⟶ Wₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  [(characterRestrict iW).range.FiniteIndex]
  (I : Type u) [Fintype I] (e₀ : T₀.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hcG : IsCentral iG) (hu : iW = iG ≫ AffineWeil.unit K L GLₙ)

set_option hygiene false in
local notation "A" => intrinsicSubgroup K T₀
set_option hygiene false in
local notation "HG" => normOneSubgroup K GLₙ
set_option hygiene false in
local notation "θG" => MonoidHom.id HG
set_option hygiene false in
local notation "ΘG" => MonoidHom.id (AdelicGroupPoints K GLₙ)
set_option hygiene false in
local notation "DG" => normOneDecompositionMulEquiv K GLₙ T₀ iG hiG I e₀ hcG
set_option hygiene false in
local notation "αG" => normalizedPositiveHaarMeasure K GLₙ T₀ iG hiG I e₀ hcG

set_option maxHeartbeats 5000000 in
include hu in
/-- Local concordance, including the unit tests, gives vanishing of the averaged
orbital integral at a rational regular elliptic class outside the rational norm image. -/
theorem averagedOrbitalIntegral_eq_zero_of_not_rationalNorm
    (hLG : GeneralLinearLocalGlobalNormStatement.{u}) (hσ : IsCyclicAlgebra σ l)
    [(Measure.haar : Measure HG).IsMulRightInvariant]
    (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
    (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)
    (φ : AdelicGroupPoints K Wₙ → ℂ) (f : AdelicGroupPoints K GLₙ → ℂ)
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
    (hunit : ∀ (v : FinitePlace K), Sum.inr v ∉ S →
      AreConcordant (localGalois K L σ (.inr v)) l
        (NF.coordinateMeasure (localGLHomeomorph K n (.inr v)))
        (NE.coordinateMeasure (localPointsHomeomorph K L n (.inr v)))
        (weilUnitTest K L n v) (glUnitTest K n v))
    (v : FinitePlace K) (q : HG) (hq : q ∈ rationalNormOneSubgroup K GLₙ)
    (hell : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n q.val))))
    (hnorm : ∀ r ∈ rationalNormOneSubgroup K Wₙ, ∀ y : GL (Fin n) L,
      weilAdelicMap K L n (weilAdelicNorm K L n σ l r.val) * AdelicGL.rational L n y ≠
        AdelicGL.rational L n y * glAdelicMap K L n q.val)
    (μq : Measure (twistedCentralizer θG q))
    [μq.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μq] [μq.IsOpenPosMeasure]
    (νq : Measure (LeftQuotient (twistedCentralizer θG q)))
    (hνq : IsCompatible (twistedCentralizer θG q) Measure.haar μq νq) :
    orbitalIntegral q νq (fun x => ∫ a, f (positivePointMap K GLₙ T₀ iG a * x) ∂αG) = 0 := by
  classical
  obtain ⟨Q₀, hq₀, hqL⟩ := exists_glAdelicMap_eq_rational K L n (g := q.val)
    (rationalNormOneSubgroupInclusion K GLₙ ⟨q, hq⟩).property
  have hQ := isRegularElliptic_of_finite_place K n v Q₀ (hq₀ ▸ hell)
  have hn : ¬ IsNorm σ l Q₀ := by
    intro h
    obtain ⟨r, hr, y, hy⟩ := exists_relation_of_isNorm K L n σ l hqL h
    exact hnorm r hr y hy
  have hnotAll : ¬ ∀ i : Place K, IsNorm (localGalois K L σ i) l
      (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) Q₀) :=
    fun h => hn (hLG K L σ l hσ n Q₀ hQ h)
  obtain ⟨i, hi⟩ := not_forall.mp hnotAll
  rw [← localize_gl_rational K n hq₀] at hi
  have hsep : IsRegularSemisimple (localGLEquiv K n i (atPlace K GLₙ i q.val)) := by
    rw [localize_gl_rational K n hq₀]
    change ((Q₀.val.map (algebraMap K (placeCompletion K i))).charpoly).Separable
    rw [Matrix.charpoly_map]
    exact (Polynomial.separable_map _).mpr hQ.1
  have hOrb := isClosed_gl_normOneOrbit K n T₀ iG hiG I e₀ hcG q hq₀ hQ.1
  let C := twistedCentralizer θG q
  let : IsTopologicalGroup A := positiveIsTopologicalGroup K T₀ I e₀
  let : LocallyCompactSpace A := positiveLocallyCompactSpace K T₀ I e₀
  let : SecondCountableTopology A := positiveSecondCountableTopology K T₀ I e₀
  let : (αG).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure K GLₙ T₀ iG hiG I e₀ hcG
  let : SigmaFinite αG := normalizedPositiveHaarMeasure_sigmaFinite K GLₙ T₀ iG hiG I e₀ hcG
  let : (αG).IsMulRightInvariant :=
    normalizedPositiveHaarMeasure_isMulRightInvariant K GLₙ T₀ iG hiG I e₀ hcG
  let : (Measure.haar : Measure (AdelicGroupPoints K GLₙ)).IsMulRightInvariant :=
    ambientHaar_isMulRightInvariant K GLₙ T₀ iG hiG I e₀ hcG
  have hC : IsClosed (C : Set HG) := isClosed_twistedCentralizer θG continuous_id q
  let : SigmaCompactSpace C := hC.sigmaCompactSpace
  let : SigmaFinite μq := SigmaFinite.of_isFiniteMeasureOnCompacts μq
  let : LocallyCompactSpace (LeftQuotient C) := leftQuotient_locallyCompactSpace C
  let : SecondCountableTopology (LeftQuotient C) :=
    (leftQuotient_isOpenQuotientMap C).secondCountableTopology
  let : νq.Regular := hνq.regular

  have hDG (a : A) (x : HG) : ΘG (DG (a, x)) = DG (a, θG x) := rfl
  have hqD := (normOneDecompositionMulEquiv_one_left T₀ I e₀ iG hiG hcG q).symm
  let E := fullFactorCentralizerProductEquiv DG ΘG θG hDG q q.val hqD
  let M := fullFactorCentralizerMeasure DG ΘG θG hDG q q.val hqD αG μq
  let ν := Measure.map (fullFactorOrbitQuotient DG ΘG θG hDG q q.val hqD) νq
  let : μq.IsMulLeftInvariant := ⟨fun t => by
    have hm : (t * ·) = (· * t) := funext fun s =>
      generalLinearRegularCentralizerCommutative K n v ⟨q, hq⟩ hell t s
    rw [hm, map_mul_right_eq_self]⟩
  let : μq.IsHaarMeasure := { }
  let : M.IsHaarMeasure := by
    change (fullFactorCentralizerMeasure DG ΘG θG hDG q q.val hqD αG μq).IsHaarMeasure
    rw [fullFactorCentralizerMeasure_eq_map]
    exact E.isHaarMeasure_map _
  let : M.IsMulRightInvariant := inferInstanceAs
    (fullFactorCentralizerMeasure DG ΘG θG hDG q q.val hqD αG μq).IsMulRightInvariant
  have hcomp := isCompatible_fullFactor DG ΘG θG hDG q q.val hqD hC αG Measure.haar μq νq hνq
  change IsCompatible (twistedCentralizer ΘG q.val)
    (Measure.map (normOneDecomposition K GLₙ T₀ iG hiG I e₀) ((αG).prod Measure.haar)) M ν at hcomp
  rw [map_normalizedPositiveHaarMeasure_prod K GLₙ T₀ iG hiG I e₀ hcG] at hcomp

  change twistedOrbitalIntegral θG q νq (fun x => ∫ a, f (DG (a, x)) ∂αG) = 0
  rw [twistedOrbitalIntegral_average_fullFactor DG θG q continuous_id hOrb αG νq f hfc hfcs]
  suffices hz : ∀ a : A, twistedOrbitalIntegral θG q νq (fun x => f (DG (a, x))) = 0 by
    calc
      _ = ∫ _ : A, (0 : ℂ) ∂αG := integral_congr_ae (Filter.Eventually.of_forall hz)
      _ = 0 := integral_zero _ _
  intro a
  obtain ⟨b, hb⟩ := (powHomeomorph (positiveLogCoordinateEquiv K T₀ I e₀) hσ.pos.ne').surjective a
  change b ^ l = a at hb
  have hT : IsSplitTorus T₀.toGrp := ⟨I, inferInstance, ⟨e₀⟩⟩
  obtain ⟨φbS, fbS, _, hfb, hconcb⟩ :=
    exists_positiveTranslate_localFactors T₀ iG iW hcG hu NE NF φ f φS fS hT hS hφ hf hconc b
  rw [hb] at hfb
  let fa := fun x => f (positivePointMap K GLₙ T₀ iG a * x)
  have hslice : orbitalIntegral q.val ν fa =
      twistedOrbitalIntegral θG q νq (fun x => f (DG (a, x))) := by
    change twistedOrbitalIntegral ΘG q.val ν fa = _
    rw [twistedOrbitalIntegral_fullFactor DG ΘG θG hDG q q.val hqD νq fa]
    simp only [fa, normOneDecompositionMulEquiv_apply, map_one, one_mul]
  rw [← hslice]
  refine adelicOrbitalIntegral_eq_zero_of_place_offNorm σ S i
    (fun j => fbS j ∘ localGLHomeomorph K n j) fa hfb
    (NF.coordinateMeasure (localGLHomeomorph K n i)) ?_ q.val hsep hi Measure.haar M ν hcomp
  by_cases hiS : i ∈ S
  · rw [ite_eq_left hiS]
    have hfun : (fbS i ∘ localGLHomeomorph K n i) ∘ (localGLEquiv K n i).symm = fbS i := by
      ext x
      exact congrArg (fbS i) ((localGLEquiv K n i).apply_symm_apply x)
    rw [hfun]
    exact (hconcb i hiS).1
  · cases i with
    | inl w => exact (hiS (hS w)).elim
    | inr v =>
      rw [ite_eq_right hiS]
      change VanishesOffNorms (localGalois K L σ (.inr v)) l _ _
      have hfun : ((glIntegralFamily K n (.inr v) : Set _).indicator 1) ∘
          (localGLEquiv K n (.inr v)).symm = glUnitTest K n v := by
        change ((glIntegralSubgroup K n v : Set _).indicator (fun _ => (1 : ℂ))) ∘
          (localGLEquiv K n (.inr v)).symm = glUnitTest K n v
        rw [← glUnitTest_comp]
        ext x
        exact congrArg (glUnitTest K n v) ((localGLEquiv K n (.inr v)).apply_symm_apply x)
      rw [hfun]
      exact (hunit v hiS).1

end Langlands.TraceFormula
