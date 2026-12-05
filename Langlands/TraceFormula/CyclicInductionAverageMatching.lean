import Langlands.TraceFormula.CyclicInductionNormOneCentralizer
import Langlands.TraceFormula.CyclicInductionPositiveTranslation
import Langlands.TraceFormula.CyclicInductionIntegralCosets
import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData
import Langlands.TraceFormula.GeneralLinearBaseChangeHaarData

/-! # Averaged orbital integrals for cyclic induction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map
  subgroupSecondCountable' subgroupBorelSpace'

set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

private theorem compatible_smul_ambient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {C : Subgroup G} [MeasurableSpace C]
    [MeasurableMul C] [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    {μG : Measure G} {μC : Measure C} [μC.IsMulRightInvariant] {ν : Measure (LeftQuotient C)}
    (h : IsCompatible C μG μC ν) {s : ℝ≥0} (hs : s ≠ 0) :
    IsCompatible C (s • μG) μC (s • ν) where
  nonzero := by
    intro h0
    apply h.nonzero
    rw [← inv_smul_smul₀ hs ν, h0, smul_zero]
  regular := by
    have := h.regular
    infer_instance
  right_invariant g := (h.right_invariant g).smul_measure s
  averaging_integrable f hf hc := (h.averaging_integrable f hf hc).smul_measure_nnreal
  integral_formula f hf hc := by
    rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, h.integral_formula f hf hc]

private theorem map_after_transport {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [BorelSpace X] [BorelSpace Y]
    (P : X ≃ₜ Y) (E : X → Z) (hE : Measurable E) (M : Measure X) :
    Measure.map (E ∘ P.symm) (Measure.map P M) = Measure.map E M := by
  have hP : Measurable (P : X → Y) := P.continuous.measurable
  have hP' : Measurable (P.symm : Y → X) := P.symm.continuous.measurable
  rw [Measure.map_map (hE.comp hP') hP]
  congr 1
  funext x
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]

private theorem map_product_comparison {A B C D X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : A → C} {g : B → D} {F : A × B → X} {G : C × D → Y} {E : X → Y}
    (hf : Measurable f) (hg : Measurable g) (hF : Measurable F) (hG : Measurable G)
    (hE : Measurable E) (hcomp : E ∘ F = G ∘ Prod.map f g)
    {α : Measure A} {μB : Measure B} {β : Measure C} {μD : Measure D}
    [SFinite μB] [SFinite μD] {s : ℝ≥0}
    (hα : Measure.map f α = s • β) (hμB : Measure.map g μB = μD) :
    Measure.map E (Measure.map F (α.prod μB)) = s • Measure.map G (β.prod μD) := by
  rw [Measure.map_map hE hF, hcomp, ← Measure.map_map hG (hf.prodMap hg),
    ← Measure.map_prod_map _ _ hf hg, hα, hμB, Measure.prod_smul_left,
    Measure.map_smul _ hG.aemeasurable]

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {l : ℕ} (b : Module.Basis (Fin l) K L)
  {m : ℕ} {S : Finset (Place K)}
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH)
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG)

set_option hygiene false in
local notation "A₁" => intrinsicSubgroup L TH
set_option hygiene false in
local notation "A₂" => intrinsicSubgroup K TG
set_option hygiene false in
local notation "H₁" => normOneSubgroup L Hₘ
set_option hygiene false in
local notation "G₁" => normOneSubgroup K Gₘₗ
set_option hygiene false in
local notation "αH" => normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
set_option hygiene false in
local notation "αG" => normalizedPositiveHaarMeasure K Gₘₗ TG iG hiG IG eG hcG
set_option hygiene false in
local notation "DH" => normOneDecompositionMulEquiv L Hₘ TH iH hiH IH eH hcH
set_option hygiene false in
local notation "DG" => normOneDecompositionMulEquiv K Gₘₗ TG iG hiG IG eG hcG
set_option hygiene false in
local notation "P" => weilAdelicComparison K L m
set_option hygiene false in
local notation "CH" => twistedCentralizer (MonoidHom.id H₁) r
set_option hygiene false in
local notation "CG" => twistedCentralizer (MonoidHom.id G₁) q
set_option hygiene false in
local notation "ωOne" => ω.comp (G₁).subtype

/-- The factor between the adelic Haar measure of the Weil restriction and the image of the
adelic Haar measure over the extension. -/
def inductionWeilHaarScalar (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (m : ℕ) : ℝ≥0 :=
  haarScalarFactor (haar : Measure (AdelicGroupPoints K Wₘ))
    (Measure.map (P).symm (haar : Measure (AdelicGroupPoints L Hₘ)))

theorem inductionWeilHaarScalar_pos (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] (m : ℕ) :
    0 < inductionWeilHaarScalar K L m := by
  have := (P).symm.isHaarMeasure_map (haar : Measure (AdelicGroupPoints L Hₘ))
  exact haarScalarFactor_pos_of_isHaarMeasure _ _

private theorem haar_eq_inductionWeilHaarScalar :
    (haar : Measure (AdelicGroupPoints K Wₘ)) = inductionWeilHaarScalar K L m •
      Measure.map (P).symm (haar : Measure (AdelicGroupPoints L Hₘ)) := by
  have := (P).symm.isHaarMeasure_map (haar : Measure (AdelicGroupPoints L Hₘ))
  exact isMulLeftInvariant_eq_smul _ _

theorem inductionWeilHaar_isMulRightInvariant
    [(haar : Measure (AdelicGroupPoints L Hₘ)).IsMulRightInvariant] :
    (haar : Measure (AdelicGroupPoints K Wₘ)).IsMulRightInvariant := by
  rw [haar_eq_inductionWeilHaarScalar]
  let := isMulRightInvariant_map (P).symm (haar : Measure (AdelicGroupPoints L Hₘ))
  exact isMulRightInvariant_smul_nnreal _

private theorem integral_of_positive_matching
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace B] [BorelSpace B] (e : A ≃ₜ B)
    (α : Measure A) (β : Measure B) (s k h : ℝ≥0) (hs : s ≠ 0) (hk : k ≠ 0)
    (hm : Measure.map e α = s • β) (F : A → ℂ) (G : B → ℂ)
    (he : ∀ a, ((s * k : ℝ≥0) : ℂ) * F a = (h : ℂ) * G (e a)) :
    (∫ a, F a ∂α) = (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) * ∫ b, G b ∂β := by
  have heq : ((s * k : ℝ≥0) : ℂ) * (∫ a, F a ∂α) = (h : ℂ) * (∫ a, G (e a) ∂α) := by
    simp only [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall he)
  have heG : (∫ a, G (e a) ∂α) = (s : ℂ) * ∫ b, G b ∂β := by
    change (∫ a, G (e.toMeasurableEquiv a) ∂α) = _
    rw [← integral_map_equiv e.toMeasurableEquiv G]
    change (∫ b, G b ∂Measure.map e α) = _
    rw [hm, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [heG] at heq
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast at heq ⊢
  apply mul_left_cancel₀ (mul_ne_zero hs' hk')
  rw [heq]
  field_simp

variable [(haar : Measure H₁).IsMulRightInvariant] [(haar : Measure G₁).IsMulRightInvariant]

set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- With the norm-one centralizer measure transported by induction, local matching yields
matching orbital integrals of the positive-center averages. -/
theorem inductionAveragedOrbitalIntegral_matching
    (hm : 0 < m) (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (NH : AdelicHaarFactors K Wₘ (localIntegralFamily K L m) S)
    (NG : AdelicHaarFactors K Gₘₗ (glIntegralFamily K (m * l)) S)
    (κ : HeckeCharacter K) (hκ : κ.HasNormKernel L)
    (ω : AdelicGroupPoints K Gₘₗ →* Circle)
    (hω : ∀ g, (ω g : ℂ) = (κ.adelicDeterminant (m * l)
      (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) : ℂ))
    (hωc : Continuous ω)
    (r' : GL (Fin m) L) (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (hrreg : IsRegularSemisimple r')
    (r : H₁) (q : G₁)
    (hr' : GeneralLinearGroupPoints.adelicHomeomorph L m r.val = AdelicGL.rational L m r')
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q.val =
      AdelicGL.rational K (m * l) (restrictionEmbedding b m r'))
    (hr_loc : ∀ i, localPointsHomeomorph K L m i (atPlace K Wₘ i ((P).symm r.val)) =
      localRational K L m i r')
    (hq_loc : ∀ i, localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i q.val) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) (restrictionEmbedding b m r'))
    (Δ : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (hΔfin : (Function.mulSupport fun i => Δ i (localRational K L m i r')).Finite)
    (hΔprod : ∏ᶠ i, Δ i (localRational K L m i r') = 1)
    (hΔarch : ∀ (w : InfinitePlace K) (z : (placeCompletion K (.inl w))ˣ) x,
      Δ (.inl w) (GeneralLinear.scalar
        (Units.map (algebraMap (placeCompletion K (.inl w))
          (LocalBaseChangeAlgebra K L (.inl w))).toMonoidHom (z * z)) * x) = Δ (.inl w) x)
    (f : AdelicGroupPoints L Hₘ → ℂ) (φ : AdelicGroupPoints K Gₘₗ → ℂ)
    (fS : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (φS : ∀ i, GeneralLinear (m * l) (placeCompletion K i) → ℂ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localPointsHomeomorph K L m i)
      (localIntegralFamily K L m) (f ∘ P))
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localGLHomeomorph K (m * l) i)
      (glIntegralFamily K (m * l)) φ)
    (hfc : Continuous f) (hfcs : HasCompactSupport f)
    (hφc : Continuous φ) (hφcs : HasCompactSupport φ)
    (hmatch : ∀ i ∈ S, AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b i) m) (localCharacter ω i) (Δ i)
      (NG.coordinateMeasure (localGLHomeomorph K (m * l) i))
      (NH.coordinateMeasure (localPointsHomeomorph K L m i)) (φS i) (fS i))
    (hunit : ∀ (v : FinitePlace K), Sum.inr v ∉ S → AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m) (localCharacter ω (.inr v))
      (Δ (.inr v)) (NG.coordinateMeasure (localGLHomeomorph K (m * l) (.inr v)))
      (NH.coordinateMeasure (localPointsHomeomorph K L m (.inr v)))
      (glUnitTest K (m * l) v) (weilUnitTest K L m v))
    [MeasurableSpace (LeftQuotient CH)] [BorelSpace (LeftQuotient CH)]
    [MeasurableSpace (LeftQuotient CG)] [BorelSpace (LeftQuotient CG)]
    (μr : Measure CH) [μr.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μr] [μr.IsOpenPosMeasure]
    (μq : Measure CG) [μq.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μq] [μq.IsOpenPosMeasure]
    (hmap : Measure.map (inductionNormOneCentralizerEquiv b r' hr r q hr' hq) μr = μq)
    (νr : Measure (LeftQuotient CH)) (hνr : IsCompatible CH haar μr νr)
    (νq : Measure (LeftQuotient CG)) (hνq : IsCompatible CG haar μq νq)
    (hωOne : ∀ c ∈ CG, ωOne c = 1) :
    orbitalIntegral r νr (fun x => ∫ a, f (positivePointMap L Hₘ TH iH a * x) ∂αH) =
      (((NH.scalar : ℝ) / ((inductionWeilHaarScalar K L m : ℝ) * (NG.scalar : ℝ)) : ℝ) : ℂ) *
        weightedOrbitalIntegral ωOne q hωOne νq
          (fun x => ∫ a, φ (positivePointMap K Gₘₗ TG iG a * x) ∂αG) := by
  classical
  let rW := (P).symm r.val
  let CHfull := twistedCentralizer (MonoidHom.id (AdelicGroupPoints L Hₘ)) r.val
  let CW := twistedCentralizer (MonoidHom.id (AdelicGroupPoints K Wₘ)) rW
  let CGfull := twistedCentralizer (MonoidHom.id (AdelicGroupPoints K Gₘₗ)) q.val
  let : IsTopologicalGroup A₁ := positiveIsTopologicalGroup L TH IH eH
  let : LocallyCompactSpace A₁ := positiveLocallyCompactSpace L TH IH eH
  let : SecondCountableTopology A₁ := positiveSecondCountableTopology L TH IH eH
  let : IsTopologicalGroup A₂ := positiveIsTopologicalGroup K TG IG eG
  let : LocallyCompactSpace A₂ := positiveLocallyCompactSpace K TG IG eG
  let : SecondCountableTopology A₂ := positiveSecondCountableTopology K TG IG eG
  have : (αH).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure L Hₘ TH iH hiH IH eH hcH
  have : (αG).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure K Gₘₗ TG iG hiG IG eG hcG
  have : SigmaFinite αH := normalizedPositiveHaarMeasure_sigmaFinite L Hₘ TH iH hiH IH eH hcH
  have : SigmaFinite αG := normalizedPositiveHaarMeasure_sigmaFinite K Gₘₗ TG iG hiG IG eG hcG
  have : (αH).IsMulRightInvariant :=
    normalizedPositiveHaarMeasure_isMulRightInvariant L Hₘ TH iH hiH IH eH hcH
  have : (αG).IsMulRightInvariant :=
    normalizedPositiveHaarMeasure_isMulRightInvariant K Gₘₗ TG iG hiG IG eG hcG
  have : (haar : Measure (AdelicGroupPoints L Hₘ)).IsMulRightInvariant :=
    ambientHaar_isMulRightInvariant L Hₘ TH iH hiH IH eH hcH
  have : (haar : Measure (AdelicGroupPoints K Gₘₗ)).IsMulRightInvariant :=
    ambientHaar_isMulRightInvariant K Gₘₗ TG iG hiG IG eG hcG
  have : (haar : Measure (AdelicGroupPoints K Wₘ)).IsMulRightInvariant := inductionWeilHaar_isMulRightInvariant
  have hCr := isClosed_twistedCentralizer (MonoidHom.id H₁) continuous_id r
  have hCq := isClosed_twistedCentralizer (MonoidHom.id G₁) continuous_id q
  let : SigmaCompactSpace CH := hCr.sigmaCompactSpace
  let : SigmaCompactSpace CG := hCq.sigmaCompactSpace
  let : SigmaFinite μr := SigmaFinite.of_isFiniteMeasureOnCompacts μr
  let : SigmaFinite μq := SigmaFinite.of_isFiniteMeasureOnCompacts μq
  let : LocallyCompactSpace (LeftQuotient CH) := leftQuotient_locallyCompactSpace _
  let : LocallyCompactSpace (LeftQuotient CG) := leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient CH) := (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  let : SecondCountableTopology (LeftQuotient CG) := (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  have : νr.Regular := hνr.regular
  have : νq.Regular := hνq.regular
  let Ψ := positivePointInductionEquiv b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm
  let e := inductionNormOneCentralizerEquiv b r' hr r q hr' hq
  let s := haarScalarFactor (Measure.map Ψ αH) αG
  have : (Measure.map Ψ αH).IsHaarMeasure := Ψ.isHaarMeasure_map _
  have hs : Measure.map Ψ αH = s • αG := isMulLeftInvariant_eq_smul _ _
  have hs0 : s ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure (Measure.map Ψ αH) αG).ne'
  let t := inductionWeilHaarScalar K L m
  have ht0 : t ≠ 0 := (inductionWeilHaarScalar_pos K L m).ne'
  have hrD := (normOneDecompositionMulEquiv_one_left TH IH eH iH hiH hcH r).symm
  have hqD := (normOneDecompositionMulEquiv_one_left TG IG eG iG hiG hcG q).symm
  let MH := fullFactorCentralizerMeasure DH _ _ (fullFactor_id_comm DH) r r.val hrD αH μr
  let MG := fullFactorCentralizerMeasure DG _ _ (fullFactor_id_comm DG) q q.val hqD αG μq
  let νH := Measure.map (fullFactorOrbitQuotient DH _ _ (fullFactor_id_comm DH) r r.val hrD) νr
  let νG := Measure.map (fullFactorOrbitQuotient DG _ _ (fullFactor_id_comm DG) q q.val hqD) νq
  have hH := isCompatible_fullFactor DH _ _ (fullFactor_id_comm DH) r r.val hrD hCr αH haar μr νr hνr
  have hG := isCompatible_fullFactor DG _ _ (fullFactor_id_comm DG) q q.val hqD hCq αG haar μq νq hνq
  change IsCompatible CHfull
    (Measure.map (normOneDecomposition L Hₘ TH iH hiH IH eH) ((αH).prod haar)) MH νH at hH
  change IsCompatible CGfull
    (Measure.map (normOneDecomposition K Gₘₗ TG iG hiG IG eG) ((αG).prod haar)) MG νG at hG
  rw [map_normalizedPositiveHaarMeasure_prod L Hₘ TH iH hiH IH eH hcH] at hH
  rw [map_normalizedPositiveHaarMeasure_prod K Gₘₗ TG iG hiG IG eG hcG] at hG
  let PW := WeightedOrbitalEquiv.centralizerEquiv (P).symm r.val
  let PQ := WeightedOrbitalEquiv.quotientEquiv (P).symm r.val
  let MW := Measure.map PW MH
  let νW := t • Measure.map PQ νH
  have hW := compatible_smul_ambient (WeightedOrbitalEquiv.isCompatible_map (P).symm r.val haar MH νH hH) ht0
  change IsCompatible CW (t • Measure.map (P).symm (haar : Measure (AdelicGroupPoints L Hₘ))) MW νW at hW
  rw [← haar_eq_inductionWeilHaarScalar] at hW
  have : IsFiniteMeasureOnCompacts MW := IsFiniteMeasureOnCompacts.map MH PW.toHomeomorph
  have : MW.IsOpenPosMeasure := PW.continuous.isOpenPosMeasure_map PW.surjective
  let EH := adelicInductionCentralizerEquiv r' hr r.val q.val hr' hq
  let E := PW.symm.trans EH
  have hE (c : CW) : (E c).val = adelicInduction K L b m (P c.val) := by
    change (EH (PW.symm c)).val = _
    rw [adelicInductionCentralizerEquiv_apply]
    congr 1
  have hEloc (i : Place K) (c : CW) : localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i (E c)) =
      algebraRestrictionEmbedding (localBasis K L b i) m
        (localPointsHomeomorph K L m i (atPlace K Wₘ i c)) := by
    rw [hE]
    exact localGLEquiv_atPlace_adelicInduction K L b m c.val i
  have hωfull : ∀ c ∈ CGfull, ω c = 1 := by
    intro c hc
    obtain ⟨z, hz⟩ := E.surjective ⟨c, hc⟩
    change ω (⟨c, hc⟩ : CGfull).val = 1
    rw [← hz, hE]
    exact inductionCharacter_adelicInduction b κ hκ ω hω (P z.val)
  have hM : Measure.map E MW = s • MG := by
    let FH := fullFactorCentralizerProductEquiv DH _ _ (fullFactor_id_comm DH) r r.val hrD
    let FG := fullFactorCentralizerProductEquiv DG _ _ (fullFactor_id_comm DG) q q.val hqD
    have hcomp : (EH ∘ FH : A₁ × CH → CGfull) = FG ∘ Prod.map Ψ e := by
      funext p
      apply Subtype.ext
      change (EH (FH p)).val = (FG (Ψ p.1, e p.2)).val
      rw [adelicInductionCentralizerEquiv_apply, fullFactorCentralizerProductEquiv_val,
        fullFactorCentralizerProductEquiv_val, normOneDecompositionMulEquiv_apply,
        normOneDecompositionMulEquiv_apply, map_mul,
        adelicInduction_positivePointMap b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm,
        ← inductionNormOneCentralizerEquiv_apply b r' hr r q hr' hq]
    have mEH : Measurable (EH : CHfull → CGfull) := EH.continuous.measurable
    have mFH : Measurable (FH : A₁ × CH → CHfull) := FH.continuous.measurable
    have mFG : Measurable (FG : A₂ × CG → CGfull) := FG.continuous.measurable
    have : SecondCountableTopologyEither A₁ CH := ⟨Or.inl ‹SecondCountableTopology A₁›⟩
    have : SecondCountableTopologyEither A₂ CG := ⟨Or.inl ‹SecondCountableTopology A₂›⟩
    have mΨ : Measurable Ψ := Ψ.continuous.measurable
    have me : Measurable e := e.continuous.measurable
    have htransport : Measure.map E MW = Measure.map EH MH :=
      map_after_transport PW.toHomeomorph EH mEH MH
    rw [htransport]
    rw [show MH = _ from fullFactorCentralizerMeasure_eq_map DH _ _ _ _ _ hrD αH μr,
      show MG = _ from fullFactorCentralizerMeasure_eq_map DG _ _ _ _ _ hqD αG μq]
    exact map_product_comparison mΨ me mFH mFG mEH hcomp hs hmap
  obtain ⟨C, hC⟩ := inductionCharacter_exists_awayUnit κ ω hω hκ.hasFiniteOrder
  obtain ⟨T, hST, hCT, hΔT, hgood, htail⟩ :=
    induction_exists_goodPlaces b r' hr S C hS rW q.val hr_loc hq_loc Δ hΔfin hΔprod
  have hEunit : ∀ i ∉ T, ∀ c : CW, atPlace K Gₘₗ i (E c) ∈ glIntegralFamily K (m * l) i ↔
      atPlace K Wₘ i c ∈ localIntegralFamily K L m i := by
    intro i hi c
    cases i with
    | inl w => exact (hi (hST (hS w))).elim
    | inr v =>
      change localGLHomeomorph K (m * l) (.inr v) (atPlace K Gₘₗ (.inr v) (E c)) ∈
          Langlands.GeneralLinearGroup.integralSubgroup (Fin (m * l)) (v.adicCompletionIntegers K).toSubring ↔
        localPointsHomeomorph K L m (.inr v) (atPlace K Wₘ (.inr v) c) ∈
          Langlands.GeneralLinearGroup.integralSubgroup (Fin m) (localIntegers K L v)
      rw [hEloc]
      exact algebraRestrictionEmbedding_mem_integralSubgroup_iff (hgood v hi) m _
  let OH (a : A₁) := orbitalIntegral r νr (fun x => f (DH (a, x)))
  let OG (a : A₂) := weightedOrbitalIntegral ωOne q hωOne νq (fun x => φ (DG (a, x)))
  have hpoint (a : A₁) : ((s * (t * NG.scalar) : ℝ≥0) : ℂ) * OH a = (NH.scalar : ℂ) * OG (Ψ a) := by
    let fa := fun x => f (positivePointMap L Hₘ TH iH a * x)
    let φa := fun x => φ (positivePointMap K Gₘₗ TG iG (Ψ a) * x)
    obtain ⟨faS, φaS, hfa, hφa, hmatcha⟩ := induction_exists_positiveTranslate_localFactors
      b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm hS ω Δ hΔarch
      (fun i => NG.coordinateMeasure (localGLHomeomorph K (m * l) i))
      (fun i => NH.coordinateMeasure (localPointsHomeomorph K L m i)) f φ fS φS hf hφ hmatch a
    have hh := inductionFullOrbitalIntegral_matching b NH NG hS r' hr rW q.val hr_loc hq_loc
      ω hωfull Δ T hST hΔT htail E hEloc hEunit (hC T hCT fun w => hST (hS w))
      MW MG s hM νW hW νG hG (fa ∘ P) φa faS φaS hfa hφa (by
        intro i _
        by_cases hi : i ∈ S
        · simpa only [ite_eq_left hi] using hmatcha i hi
        · cases i with
          | inl w => exact (hi (hS w)).elim
          | inr v => simpa only [ite_eq_right hi] using hunit v hi)
    have hwslice : orbitalIntegral rW νW (fa ∘ P) = (t : ℂ) * OH a := by
      unfold νW
      rw [show orbitalIntegral rW (t • Measure.map PQ νH) (fa ∘ P) =
          (t : ℂ) * orbitalIntegral rW (Measure.map PQ νH) (fa ∘ P) from by
            unfold orbitalIntegral twistedOrbitalIntegral
            rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]]
      rw [orbitalIntegral_map_quotientEquiv (P).symm]
      have hfun : (fa ∘ P) ∘ (P).symm = fa := by
        funext x
        simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
      rw [hfun]
      change (t : ℂ) * twistedOrbitalIntegral (MonoidHom.id _) r.val νH fa = _
      rw [twistedOrbitalIntegral_fullFactor DH _ _ (fullFactor_id_comm DH) r r.val hrD νr fa]
      simp only [fa, OH, orbitalIntegral, normOneDecompositionMulEquiv_apply, map_one, one_mul]
    have hgslice : weightedOrbitalIntegral ω q.val hωfull νG φa = OG (Ψ a) := by
      rw [weightedOrbitalIntegral_fullFactor DG q q.val hqD ω hωfull νq φa]
      unfold OG weightedOrbitalIntegral
      congr 1
      funext x
      induction x using Quotient.inductionOn with
      | h x =>
        simp only [weightedOrbitFunction_mk, fullFactorWeight_apply,
          MonoidHom.comp_apply, Subgroup.subtype_apply,
          φa, normOneDecompositionMulEquiv_apply, map_one, one_mul]
    rw [hwslice, hgslice] at hh
    push_cast at hh ⊢
    rw [← mul_assoc, mul_right_comm (s : ℂ) (t : ℂ) (NG.scalar : ℂ), mul_assoc]
    exact hh
  have hOrbH := isClosed_gl_normOneOrbit L m TH iH hiH IH eH hcH r hr' hrreg
  have hOrbG := isClosed_gl_normOneOrbit K (m * l) TG iG hiG IG eG hcG q hq hr
  change twistedOrbitalIntegral (MonoidHom.id _) r νr (fun x => ∫ a, f (DH (a, x)) ∂αH) =
    _ * weightedOrbitalIntegral ωOne q hωOne νq (fun x => ∫ a, φ (DG (a, x)) ∂αG)
  rw [twistedOrbitalIntegral_average_fullFactor DH (MonoidHom.id _) r continuous_id hOrbH αH νr f hfc hfcs,
    weightedOrbitalIntegral_average_fullFactor DG q hOrbG ωOne (hωc.comp continuous_subtype_val)
      hωOne αG νq φ hφc hφcs]
  exact integral_of_positive_matching Ψ.toHomeomorph αH αG s (t * NG.scalar) NH.scalar hs0
    (mul_ne_zero ht0 NG.scalar_pos.ne') hs OH OG hpoint

end Langlands.TraceFormula
