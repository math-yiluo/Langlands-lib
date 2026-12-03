import Langlands.TraceFormula.GeneralLinearBaseChangeOffNorm
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof
import Langlands.TraceFormula.GeneralLinearLocalGlobalNormProof
import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationProof

/-! # Global matching of orbital integrals for cyclic base change of `GL_n` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

private theorem globalMatchingWeilAffine {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) : IsAffine (Wₙ).X.left := inferInstance

private theorem globalMatchingWeilFiniteType {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) : LocallyOfFiniteType (Wₙ).X.hom :=
  inferInstance

attribute [local irreducible] normOneSubgroup rationalNormOneSubgroup normOneAut unitGaloisAut
  AffineWeil.corepresentableBy AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

attribute [local instance] globalMatchingWeilAffine globalMatchingWeilFiniteType

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem global_matching_of_prerequisites
    (hloc : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (htop : GeneralLinearIntegralFamilyTopologyStatement.{u})
    (hLG : GeneralLinearLocalGlobalNormStatement.{u}) :
    GeneralLinearBaseChangeGlobalMatchingStatement.{u} := by
  intro K hK nK L hL nL aKL fKL σ l hσ n T₀ iG hiG fiG iW hiW fiW I hI e₀ hcG hcW hWr hGr hu
    S hS mF mE hm hFL Φ N θ incl ΦG
  let NE := weilHaarFactors K L n S hS htop mE (fun i hi => (hm i hi).2)
  let NF := glHaarFactors K L n S hS htop mF (fun i hi => (hm i hi).1)
  refine ⟨((NE.scalar : ℝ) / (NF.scalar : ℝ)) * ((l : ℝ) ^ Fintype.card I)⁻¹, ?_, ?_⟩
  · exact mul_pos (div_pos (by exact_mod_cast NE.scalar_pos) (by exact_mod_cast NF.scalar_pos))
      (inv_pos.mpr (pow_pos (by exact_mod_cast hσ.pos) _))
  intro φloc floc hφloc hfloc hmatch φ f hφ hf φOne fOne w v
  have hconc (i : Place K) (hi : i ∈ S) :
      AreConcordant (localGalois K L σ i) l
        (NF.coordinateMeasure (localGLHomeomorph K n i))
        (NE.coordinateMeasure (localPointsHomeomorph K L n i)) (φloc i) (floc i) := by
    rw [glHaarFactors_coordinateMeasure_of_mem K L n S hS htop mF _ hi,
      weilHaarFactors_coordinateMeasure_of_mem K L n S hS htop mE _ hi]
    exact hmatch i hi
  have hunit := unitConcordance_of_haarFactors K L n σ l NE NF hFL
  have hφc : Continuous φ :=
    continuous_of_isAdelicFactorization K S _ ((htop K L n).2 S).1 _
      (fun i hi => (hφloc i hi).1.comp (localPointsHomeomorph K L n i).continuous) φ hφ
  have hfc : Continuous f :=
    continuous_of_isAdelicFactorization K S _ ((htop K L n).2 S).2 _
      (fun i hi => (hfloc i hi).1.comp (localGLHomeomorph K n i).continuous) f hf
  have hφcs : HasCompactSupport φ := by
    refine hasCompactSupport_of_isAdelicFactorization K S _ (htop K L n).1 ?_ _
      (fun i hi => (hφloc i hi).2.comp_homeomorph (localPointsHomeomorph K L n i).toHomeomorph)
      φ hφ
    rintro (w | v) hi
    · exact (hi (hS w)).elim
    · exact isCompact_localIntegralSubgroup K L n v
  have hfcs : HasCompactSupport f := by
    refine hasCompactSupport_of_isAdelicFactorization K S _ (isUniformlyIntegral_glIntegralFamily K n)
      ?_ _ (fun i hi => (hfloc i hi).2.comp_homeomorph (localGLHomeomorph K n i).toHomeomorph) f hf
    rintro (w | v) hi
    · exact (hi (hS w)).elim
    · exact isCompact_glIntegralSubgroup K n v
  dsimp only [θ]
  constructor
  · intro r hr q hq y hrel hell e he mQr bQr μr hμrRight hμrFinite hμrOpen νr hνr
      mQq bQq μq hμqRight νq hμ hνq
    obtain rfl := bQr.measurable_eq
    obtain rfl := bQq.measurable_eq
    obtain ⟨R₀, hr₀⟩ := exists_weilAdelicMap_eq_rational K L n (g := r.val)
      (rationalNormOneSubgroupInclusion K Wₙ ⟨r, hr⟩).property
    obtain ⟨Q₀, hq₀, hqL⟩ := exists_glAdelicMap_eq_rational K L n (g := q.val)
      (rationalNormOneSubgroupInclusion K GLₙ ⟨q, hq⟩).property
    have hnorm := weilAdelicMap_norm K L n σ l hr₀
    change weilAdelicMap K L n (weilAdelicNorm K L n σ l r.val) * AdelicGL.rational L n y =
      AdelicGL.rational L n y * glAdelicMap K L n q.val at hrel
    have hrel' := hrel
    rw [hnorm, hqL] at hrel'
    have hassoc := normAssociation_of_relation K L n σ l hrel'
    have hQ : IsRegularElliptic Q₀ := by
      rcases hell with hW | hG
      · change IsRegularElliptic (FiniteAdelicGL.localProjection L n w (AdelicGL.finite L n
          (weilAdelicMap K L n (weilAdelicNorm K L n σ l r.val)))) at hW
        rw [hnorm] at hW
        exact isRegularElliptic_of_norm_finite_place K L n σ l w hassoc hW
      · rw [hq₀] at hG
        exact isRegularElliptic_of_finite_place K n v Q₀ hG
    have hOrbW := isClosed_weil_twistedOrbit K L n σ l hσ r hr hr₀
      ⟨Q₀, ⟨y, hassoc⟩, hQ⟩
    have hOrbG := isClosed_gl_normOneOrbit K n T₀ iG hiG I e₀ hcG q hq₀ hQ.1
    have h := adelicNormPairLocalData_of_rational K L σ l n hloc hσ hq₀ hQ.1 hrel
    have hAverage := @averagedOrbitalIntegral_matching K hK nK L hL nL aKL fKL σ l n S
      T₀ iG iW hiG fiG hiW fiW I hI e₀ hcG hcW hu r q y hWr hGr
      hloc h R₀ Q₀ hr₀ hq₀ hQ.1 hOrbW hOrbG hS NE NF φ f hφc hφcs hfc hfcs
      φloc floc hφ hf hconc hunit e he μr hμrRight hμrFinite hμrOpen νr hνr μq hμqRight νq hμ hνq
    exact hAverage
  · intro q hq hell hnorm mQq bQq μq hμqRight hμqFinite hμqOpen νq hνq
    obtain rfl := bQq.measurable_eq
    have hZero := @averagedOrbitalIntegral_eq_zero_of_not_rationalNorm K L hK nK hL nL aKL fKL
      σ l n S T₀ iG iW hiG fiG fiW I hI e₀ hcG hu hLG hσ hGr hS NE NF φ f hfc hfcs
      φloc floc hφ hf hconc hunit v q hq hell hnorm μq hμqRight hμqFinite hμqOpen νq hνq
    exact hZero

/-- Global matching and off-norm vanishing for the averaged `GL_n` tests of cyclic base change. -/
theorem generalLinearBaseChangeGlobalMatching : GeneralLinearBaseChangeGlobalMatchingStatement.{u} :=
  global_matching_of_prerequisites generalLinearWeilAdelicLocalization
    generalLinearIntegralFamilyTopology generalLinearLocalGlobalNorm

end Langlands.TraceFormula
