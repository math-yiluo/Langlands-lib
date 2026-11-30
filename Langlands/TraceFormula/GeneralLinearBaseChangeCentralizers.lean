import Langlands.TraceFormula.GeneralLinearBaseChangeUnitMatching
import Langlands.TraceFormula.FullFactorTwistedOrbital
import Langlands.TraceFormula.WeilPositivePointTwist
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Full adelic centralizers of a rational norm pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {l n : ℕ}

set_option hygiene false in
local notation "τ" => unitGaloisAut K L GLₙ σ
set_option hygiene false in
local notation "HW" => normOneSubgroup K Wₙ
set_option hygiene false in
local notation "HG" => normOneSubgroup K GLₙ
set_option hygiene false in
local notation "θ" => normOneAut K τ
set_option hygiene false in
local notation "θ₁" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (normOneAut K τ))
set_option hygiene false in
local notation "Θ" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (adelicAut K τ))
set_option hygiene false in
local notation "Φ" => weilAdelicMap K L n
set_option hygiene false in
local notation "ΦG" => glAdelicMap K L n

variable {r : HW} {q : HG} {y : GL (Fin n) L}

set_option hygiene false in
local notation "C₁" => twistedCentralizer θ₁ r
set_option hygiene false in
local notation "C₂" => twistedCentralizer (MonoidHom.id HG) q
set_option hygiene false in
local notation "C₁A" => twistedCentralizer Θ (r : AdelicGroupPoints K Wₙ)
set_option hygiene false in
local notation "C₂A" =>
  twistedCentralizer (MonoidHom.id (AdelicGroupPoints K GLₙ)) (q : AdelicGroupPoints K GLₙ)

/-- Inclusion of the base adeles into the extension adeles is continuous on matrices. -/
private theorem continuous_glAdelicMap : Continuous (glAdelicMap K L n) := by
  apply Continuous.comp _ (GeneralLinearGroupPoints.adelicHomeomorph K n).continuous
  apply Continuous.units_map
  exact continuous_matrix fun _ _ => AdelicFunctoriality.continuous_adeleInclusion.comp
    (continuous_apply _ |>.comp (continuous_apply _))

set_option maxHeartbeats 1600000 in
/-- The centralizer isomorphism specified by adelic conjugation is a homeomorphism. -/
theorem normOneCentralizerEquiv_continuous
    (e : C₁ ≃* C₂)
    (he : ∀ x : C₁, ΦG (e x).val.val = (AdelicGL.rational L n y)⁻¹ * Φ x.val.val *
      AdelicGL.rational L n y) : Continuous e ∧ Continuous e.symm := by
  obtain ⟨⟨E, hE⟩, -, -⟩ := generalLinearWeilAdelicTwist K L n
  have hEΦ : (E : AdelicGroupPoints K Wₙ → AdelicGL L n) = Φ := hE
  let z := AdelicGL.rational L n y
  have hinv (x : C₂) : (e.symm x).val.val = E.symm (z * ΦG x.val.val * z⁻¹) := by
    have hx := he (e.symm x)
    rw [e.apply_symm_apply, ← hEΦ] at hx
    apply E.injective
    rw [ContinuousMulEquiv.apply_symm_apply, hx]
    change E (e.symm x).val.val = z * (z⁻¹ * E (e.symm x).val.val * z) * z⁻¹
    group
  have hcont : Continuous e.symm := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun x => (e.symm x).val.val)
    simp only [hinv]
    exact E.symm.continuous.comp ((continuous_const.mul
      ((continuous_glAdelicMap (K := K) (L := L) (n := n)).comp
        (continuous_subtype_val.comp continuous_subtype_val))).mul continuous_const)
  let : SigmaCompactSpace C₂ :=
    (isClosed_twistedCentralizer (MonoidHom.id HG) continuous_id q).sigmaCompactSpace
  let : LocallyCompactSpace C₁ :=
    (isClosed_twistedCentralizer θ₁ (θ).continuous r).locallyCompactSpace
  let : BaireSpace C₁ := BaireSpace.of_t2Space_locallyCompactSpace
  have hopen := MonoidHom.isOpenMap_of_sigmaCompact e.symm.toMonoidHom e.symm.surjective hcont
  exact ⟨e.symm.toEquiv.continuous_symm_iff.mpr hopen, hcont⟩

/-- Localization of a twisted centralizer element, in the stabilizer at a place. -/
def centralizerAtPlace {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
    (Θ₀ : AdelicGroupPoints K G →* AdelicGroupPoints K G)
    (θ₀ : ∀ i, PlaceGroupPoints K G i →* PlaceGroupPoints K G i)
    (h : ∀ g i, atPlace K G i (Θ₀ g) = θ₀ i (atPlace K G i g))
    {δ : AdelicGroupPoints K G} (i : Place K) (c : twistedCentralizer Θ₀ δ) :
    twistedCentralizer (θ₀ i) (atPlace K G i δ) :=
  ⟨atPlace K G i c.val, by
    rw [mem_twistedCentralizer]
    have he := congrArg (atPlace K G i) ((mem_twistedCentralizer Θ₀ δ c.val).mp c.property)
    simpa only [map_mul, map_inv, h] using he⟩

/-- Two full adelic centralizer elements commute if their local centralizers commute. -/
theorem centralizerAtPlace_mul_comm {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
    (Θ₀ : AdelicGroupPoints K G →* AdelicGroupPoints K G)
    (θ₀ : ∀ i, PlaceGroupPoints K G i →* PlaceGroupPoints K G i)
    (h : ∀ g i, atPlace K G i (Θ₀ g) = θ₀ i (atPlace K G i g))
    {δ : AdelicGroupPoints K G}
    (hc : ∀ (i : Place K) (c d : twistedCentralizer (θ₀ i) (atPlace K G i δ)), c * d = d * c)
    (c d : twistedCentralizer Θ₀ δ) : c * d = d * c := by
  apply Subtype.ext
  apply ext_atPlace K G
  intro i
  simp only [Subgroup.coe_mul, map_mul]
  exact congrArg Subtype.val (hc i (centralizerAtPlace Θ₀ θ₀ h i c) (centralizerAtPlace Θ₀ θ₀ h i d))

set_option maxHeartbeats 1600000 in
/-- Localization in the ordinary centralizer. -/
def ordinaryCentralizerAtPlace {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
    {δ : AdelicGroupPoints K G} (i : Place K)
    (c : twistedCentralizer (MonoidHom.id (AdelicGroupPoints K G)) δ) :
    twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G i)) (atPlace K G i δ) :=
  centralizerAtPlace (K := K) (G := G) (δ := δ)
    (MonoidHom.id (AdelicGroupPoints K G)) (fun j => MonoidHom.id (PlaceGroupPoints K G j))
    (fun _ _ => rfl) i c

/-- Localization in the twisted centralizer on the Weil restriction. -/
def weilCentralizerAtPlace (i : Place K) (c : C₁A) :
    twistedCentralizer (weilPlaceTwist K L σ n i) (atPlace K Wₙ i r.val) :=
  centralizerAtPlace (K := K) (G := Wₙ) (δ := r.val) Θ (weilPlaceTwist K L σ n)
    (fun g j => atPlace_weilAmbientTwist K L σ n g j) i c

variable (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (iG : T₀.toGrp ⟶ GLₙ) (iW : T₀.toGrp ⟶ Wₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (hiW : Function.Injective (characterRestrict iW)) [(characterRestrict iW).range.FiniteIndex]
  (I : Type u) [Fintype I] (e₀ : T₀.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hcG : IsCentral iG) (hcW : IsCentral iW) (hu : iW = iG ≫ AffineWeil.unit K L GLₙ)

set_option hygiene false in
local notation "A" => intrinsicSubgroup K T₀
set_option hygiene false in
local notation "DW" => normOneDecompositionMulEquiv K Wₙ T₀ iW hiW I e₀ hcW
set_option hygiene false in
local notation "DG" => normOneDecompositionMulEquiv K GLₙ T₀ iG hiG I e₀ hcG
set_option hygiene false in
local notation "αW" => normalizedPositiveHaarMeasure K Wₙ T₀ iW hiW I e₀ hcW
set_option hygiene false in
local notation "αG" => normalizedPositiveHaarMeasure K GLₙ T₀ iG hiG I e₀ hcG

variable [IsTopologicalGroup A]

/-- The norm-one subgroup is the slice with positive coordinate equal to one. -/
theorem normOneDecompositionMulEquiv_one_left {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine G.X.left] (i : T₀.toGrp ⟶ G) (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex] (hc : IsCentral i) (x : normOneSubgroup K G) :
    normOneDecompositionMulEquiv K G T₀ i hi I e₀ hc (1, x) = x.val := by
  rw [normOneDecompositionMulEquiv_apply, map_one, one_mul]

set_option hygiene false in
local notation "hrD" => (normOneDecompositionMulEquiv_one_left T₀ I e₀ iW hiW hcW r).symm
set_option hygiene false in
local notation "hqD" => (normOneDecompositionMulEquiv_one_left T₀ I e₀ iG hiG hcG q).symm

include hu in
private theorem weilDecomposition_twist (a : A) (x : HW) :
    Θ (DW (a, x)) = DW (a, θ₁ x) :=
  adelicAut_unitGaloisAut_normOneDecomposition K L GLₙ σ T₀ iG iW hiW I e₀ hcW hu (a, x)

set_option hygiene false in
local notation "hDW" => weilDecomposition_twist T₀ iG iW hiW I e₀ hcW hu

/-- Product coordinates on the two full adelic centralizers induce an isomorphism. -/
def fullNormCentralizerEquiv (e : C₁ ≃ₜ* C₂) : C₁A ≃ₜ* C₂A :=
  (fullFactorCentralizerProductEquiv DW Θ θ₁ hDW r r.val hrD).symm.trans
    (({ toMulEquiv := (MulEquiv.refl A).prodCongr e.toMulEquiv
        continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
        continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) } :
        A × C₁ ≃ₜ* A × C₂).trans
      (fullFactorCentralizerProductEquiv DG (MonoidHom.id _) (MonoidHom.id _) (fun _ _ => rfl)
        q q.val hqD))

set_option maxHeartbeats 3000000 in
/-- Conjugation by the rational matrix determines each local coordinate of the full comparison. -/
theorem fullNormCentralizerEquiv_atPlace
    (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (h : AdelicNormPairLocalData K L σ l n r.val q.val y) (e : C₁ ≃ₜ* C₂)
    (he : ∀ x : C₁, ΦG (e x).val.val = (AdelicGL.rational L n y)⁻¹ * Φ x.val.val *
      AdelicGL.rational L n y) (i : Place K) (c : C₁A) :
    ordinaryCentralizerAtPlace (G := GLₙ) (δ := q.val) i
        (fullNormCentralizerEquiv T₀ iG iW hiG hiW I e₀ hcG hcW hu e c) =
      h.centralizerEquiv i (weilCentralizerAtPlace i c) := by
  let FW := fullFactorCentralizerProductEquiv DW Θ θ₁ hDW r r.val hrD
  let FG := fullFactorCentralizerProductEquiv DG (MonoidHom.id _) (MonoidHom.id _) (fun _ _ => rfl)
    q q.val hqD
  let E := fullNormCentralizerEquiv T₀ iG iW hiG hiW I e₀ hcG hcW hu e
  obtain ⟨⟨a, x⟩, rfl⟩ := FW.surjective c
  have hE : E (FW (a, x)) = FG (a, e x) := by
    change FG ((FW.symm (FW (a, x))).1, e (FW.symm (FW (a, x))).2) = FG (a, e x)
    rw [ContinuousMulEquiv.symm_apply_apply]
  change ordinaryCentralizerAtPlace (G := GLₙ) (δ := q.val) i (E (FW (a, x))) = _
  rw [hE]
  apply Subtype.ext
  apply (localGLHomeomorph K n i).injective
  apply (isEmbedding_localBaseChange K L n i).injective
  refine Eq.trans ?_ (h.baseChange_centralizerEquiv i (weilCentralizerAtPlace i (FW (a, x)))).symm
  let ψ := Matrix.GeneralLinearGroup.map (n := Fin n) (placeRingHom K L i)
  let z := Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L i).toRingHom y
  have hx := congrArg ψ (he x)
  have hproj (g : AdelicGroupPoints K Wₙ) : ψ (Φ g) =
      localPointsEquiv K L n i (atPlace K Wₙ i g) := hloc K L n g i
  simp only [ψ, glAdelicMap, map_mul, map_inv, map_placeRingHom_inclusion, hproj,
    map_placeRingHom_rational] at hx
  let p := localGLEquiv K n i (atPlace K GLₙ i (positivePointMap K GLₙ T₀ iG a))
  let B := baseChange (placeCompletion K i) (LocalBaseChangeAlgebra K L i) n
  have hp : localPointsEquiv K L n i (atPlace K Wₙ i (positivePointMap K Wₙ T₀ iW a)) = B p := by
    rw [hu]
    exact localPointsEquiv_atPlace_positivePointMap K L n T₀ iG i a
  have hcomm : Commute z⁻¹ (B p) := by
    obtain ⟨t, ht⟩ := exists_scalar_atPlace_positivePointMap K n T₀ iG hcG i a
    change p = Matrix.GeneralLinearGroup.scalar (Fin n) t at ht
    rw [ht, show B = Matrix.GeneralLinearGroup.map (algebraMap (placeCompletion K i)
      (LocalBaseChangeAlgebra K L i)) from rfl, Matrix.GeneralLinearGroup.map_scalar]
    exact (Matrix.GeneralLinearGroup.scalar_commute _ z⁻¹).symm
  change B (localGLEquiv K n i (atPlace K GLₙ i (DG (a, (e x).val)))) =
    z⁻¹ * localPointsEquiv K L n i (atPlace K Wₙ i (DW (a, x.val))) * z
  rw [normOneDecompositionMulEquiv_apply, normOneDecompositionMulEquiv_apply]
  simp only [map_mul, hp]
  change _ = z⁻¹ * localPointsEquiv K L n i (atPlace K Wₙ i x.val.val) * z at hx
  change B p * B (localGLEquiv K n i (atPlace K GLₙ i (e x).val.val)) = _
  rw [hx, ← mul_assoc z⁻¹ (B p), hcomm.eq]
  simp only [mul_assoc]

variable [SecondCountableTopology A]

set_option maxHeartbeats 2000000 in
/-- The corresponding full measures differ by exactly the positive Haar scalar. -/
theorem map_fullNormCentralizerEquiv
    (e : C₁ ≃ₜ* C₂) (μr : Measure C₁) [SigmaFinite μr]
    (μq : Measure C₂) (he : Measure.map e μr = μq) (s : ℝ≥0) (hs : αW = s • αG) :
    Measure.map (fullNormCentralizerEquiv T₀ iG iW hiG hiW I e₀ hcG hcW hu e)
        (fullFactorCentralizerMeasure DW Θ θ₁ hDW r r.val hrD αW μr) =
      s • fullFactorCentralizerMeasure DG (MonoidHom.id _) (MonoidHom.id _) (fun _ _ => rfl)
        q q.val hqD αG μq := by
  let FW := fullFactorCentralizerProductEquiv DW Θ θ₁ hDW r r.val hrD
  let FG := fullFactorCentralizerProductEquiv DG (MonoidHom.id _) (MonoidHom.id _) (fun _ _ => rfl)
    q q.val hqD
  let E := fullNormCentralizerEquiv T₀ iG iW hiG hiW I e₀ hcG hcW hu e
  rw [fullFactorCentralizerMeasure_eq_map, fullFactorCentralizerMeasure_eq_map]
  change Measure.map E (Measure.map FW ((αW).prod μr)) = s • Measure.map FG ((αG).prod μq)
  have hcomp : (E ∘ FW : A × C₁ → C₂A) = FG ∘ Prod.map id e := by
    funext p
    change FG ((FW.symm (FW p)).1, e (FW.symm (FW p)).2) = FG (p.1, e p.2)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have : SecondCountableTopologyEither A C₁ := ⟨Or.inl ‹SecondCountableTopology A›⟩
  have : SecondCountableTopologyEither A C₂ := ⟨Or.inl ‹SecondCountableTopology A›⟩
  have : SFinite μq := by rw [← he]; infer_instance
  have mE : Measurable (E : C₁A → C₂A) := E.continuous.measurable
  have mFW : Measurable (FW : A × C₁ → C₁A) := FW.continuous.measurable
  have mFG : Measurable (FG : A × C₂ → C₂A) := FG.continuous.measurable
  have me : Measurable (e : C₁ → C₂) := e.continuous.measurable
  rw [Measure.map_map mE mFW, hcomp, ← Measure.map_map mFG (measurable_id.prodMap me),
    ← Measure.map_prod_map _ _ measurable_id me, Measure.map_id, he, hs, Measure.prod_smul_left,
    Measure.map_smul _ mFG.aemeasurable]

end Langlands.TraceFormula
