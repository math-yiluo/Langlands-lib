import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement
import Langlands.TraceFormula.CyclicInductionAverageMatching
import Langlands.TraceFormula.CyclicInductionRationalTerms
import Langlands.TraceFormula.CyclicInductionOffImage
import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyProof
import Langlands.TraceFormula.RigidOrbitalIntegral
import Langlands.BaseChange.CyclicInductionSpectrum

/-!
# Global matching of orbital integrals for cyclic induction
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)
set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)
set_option hygiene false in
local notation "H₁" => normOneSubgroup L Hₘ
set_option hygiene false in
local notation "G₁" => normOneSubgroup K Gₘₗ

set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 13000000 in
set_option synthInstance.maxHeartbeats 220000 in
private theorem globalMatching_of_rationalImage
    (hImage : ∀ {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
      [Algebra K L] [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {l : ℕ},
      IsCyclicAlgebra σ l → ∀ (b : Module.Basis (Fin l) K L) (m : ℕ) (κ : HeckeCharacter K),
      κ.HasNormKernel L → ∀ (q : G₁) (q' : GL (Fin (m * l)) K),
      GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q.val = AdelicGL.rational K (m * l) q' →
      IsRegularElliptic q' →
      (∀ z ∈ twistedCentralizer (MonoidHom.id G₁) q,
        κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) z.val) = 1) →
      ∃ (r' : GL (Fin m) L) (y : GL (Fin (m * l)) K), restrictionEmbedding b m r' * y = y * q') :
    GeneralLinearInductionGlobalMatchingStatement.{u} := by
  classical
  intro K _ _ L _ _ _ _ σ l hσ b m TH iH hiH _ IH _ eH hcH _ TG iG hiG _ IG _ eG hcG _
    κ hκ ω hω emb ωloc rat S hS μG μH hHaar Δ hΔ hΔarch hFL ΦH ωOne
  let htop := generalLinearIntegralFamilyTopology.{u}
  let NH := weilHaarFactors K L m S hS htop μH (fun i hi => (hHaar i hi).2)
  let NG := glHaarFactors K L (m * l) S hS htop μG (fun i hi => (hHaar i hi).1)
  let c : ℝ := (NH.scalar : ℝ) / ((inductionWeilHaarScalar K L m : ℝ) * (NG.scalar : ℝ))
  refine ⟨c, div_pos (by exact_mod_cast NH.scalar_pos) (mul_pos
    (by exact_mod_cast inductionWeilHaarScalar_pos K L m) (by exact_mod_cast NG.scalar_pos)), ?_⟩
  intro φloc floc hφloc hfloc hmatch hsupport φ f hφ hf fOne φOne w v
  obtain ⟨v₀, hv₀, hφsupport, hfsupport⟩ := hsupport
  let P := weilAdelicComparison K L m
  change IsAdelicFactorization K S (fun i => φloc i ∘ localGLHomeomorph K (m * l) i)
    (glIntegralFamily K (m * l)) φ at hφ
  change IsAdelicFactorization K S (fun i => floc i ∘ localPointsHomeomorph K L m i)
    (localIntegralFamily K L m) (f ∘ P) at hf
  have hmatch' (i : Place K) (hi : i ∈ S) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b i) m) (localCharacter ω i) (Δ i)
      (NG.coordinateMeasure (localGLHomeomorph K (m * l) i))
      (NH.coordinateMeasure (localPointsHomeomorph K L m i)) (φloc i) (floc i) := by
    rw [glHaarFactors_coordinateMeasure_of_mem K L (m * l) S hS htop μG _ hi,
      weilHaarFactors_coordinateMeasure_of_mem K L m S hS htop μH _ hi]
    exact hmatch i hi
  have hunit (v : FinitePlace K) (hv : Sum.inr v ∉ S) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m) (localCharacter ω (.inr v))
      (Δ (.inr v)) (NG.coordinateMeasure (localGLHomeomorph K (m * l) (.inr v)))
      (NH.coordinateMeasure (localPointsHomeomorph K L m (.inr v)))
      (glUnitTest K (m * l) v) (weilUnitTest K L m v) :=
    hFL v hv _ _ inferInstance inferInstance
      (glCoordinateMeasure_unit K (m * l) S (N := NG) v hv)
      (weilCoordinateMeasure_unit K L m S (N := NH) v hv)
  have hωc : Continuous ω := by
    apply continuous_induced_rng.2
    change Continuous (fun g => (ω g : ℂ))
    simp only [hω]
    exact Units.continuous_val.comp ((κ.adelicDeterminant (m * l)).continuous.comp
      (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).continuous)
  have hφc : Continuous φ :=
    continuous_of_isAdelicFactorization K S _ ((htop K L (m * l)).2 S).2 _
      (fun i hi => (hφloc i hi).1.comp (localGLHomeomorph K (m * l) i).continuous) φ hφ
  have hfc' : Continuous (f ∘ P) :=
    continuous_of_isAdelicFactorization K S _ ((htop K L m).2 S).1 _
      (fun i hi => (hfloc i hi).1.comp (localPointsHomeomorph K L m i).continuous) _ hf
  have hfP : (f ∘ P) ∘ P.symm.toHomeomorph = f := by
    funext x
    change f (P (P.symm x)) = f x
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hfc : Continuous f := hfP ▸ hfc'.comp P.symm.continuous
  have hφcs : HasCompactSupport φ := by
    refine hasCompactSupport_of_isAdelicFactorization K S _ (isUniformlyIntegral_glIntegralFamily K (m * l))
      ?_ _ (fun i hi => (hφloc i hi).2.comp_homeomorph (localGLHomeomorph K (m * l) i).toHomeomorph)
      φ hφ
    rintro (w | v) hi
    · exact (hi (hS w)).elim
    · exact isCompact_glIntegralSubgroup K (m * l) v
  have hfcs' : HasCompactSupport (f ∘ P) := by
    refine hasCompactSupport_of_isAdelicFactorization K S _ (htop K L m).1 ?_ _
      (fun i hi => (hfloc i hi).2.comp_homeomorph (localPointsHomeomorph K L m i).toHomeomorph)
      _ hf
    rintro (w | v) hi
    · exact (hi (hS w)).elim
    · exact isCompact_localIntegralSubgroup K L m v
  have hfcs : HasCompactSupport f := hfP ▸ hfcs'.comp_homeomorph P.symm.toHomeomorph
  constructor
  · intro r hr q hq r' q' y hr' hq' hy hell
      mCr bCr mRr bRr μr hμrRight hμrFinite hμrOpen νr νΓr hνr hνΓr
      mCq bCq mRq bRq μq hμqRight hμqFinite hμqOpen νq νΓq hνq hνΓq
    obtain rfl : mCr = borel _ := bCr.measurable_eq
    obtain rfl : mRr = borel _ := bRr.measurable_eq
    obtain rfl : mCq = borel _ := bCq.measurable_eq
    obtain rfl : mRq = borel _ := bRq.measurable_eq
    have hmp : 0 < m := by
      rcases hell with h | h
      · exact rank_pos_of_isRegularElliptic h
      · exact pos_of_mul_pos_left (rank_pos_of_isRegularElliptic h) (Nat.zero_le l)
    by_cases hreg : IsRegularSemisimple (restrictionEmbedding b m r')
    · let dH : TwistedGeometricMeasures (rationalNormOneSubgroup L Hₘ) (MonoidHom.id H₁) r haar :=
        ⟨μr, hμrRight, hμrFinite, hμrOpen, νr, νΓr, hνr, hνΓr⟩
      let dG : TwistedGeometricMeasures (rationalNormOneSubgroup K Gₘₗ) (MonoidHom.id G₁) q haar :=
        ⟨μq, hμqRight, hμqFinite, hμqOpen, νq, νΓq, hνq, hνΓq⟩
      refine inductionOrbitalTerm_matching b κ hκ ω hω r' hreg r hr' q q' y hq' hy dH dG fOne φOne c ?_
      intro q₀ hq₀ d₀ hm hω₀
      let := d₀.rightInvariant
      let := d₀.finiteOnCompacts
      let := d₀.openPos
      have hrreg : IsRegularSemisimple r' := by
        have h := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ r' hreg).1 ⟨0, hσ.pos⟩
        simpa only [Fin.val_mk, pow_zero, entrywiseAut_one_apply] using h
      exact inductionAveragedOrbitalIntegral_matching b TH iH hiH IH eH hcH TG iG hiG IG eG hcG
        hmp hS NH NG κ hκ ω hω hωc r' hreg hrreg r q₀ hr' hq₀
        (weilLocalComponent_of_rational K L m r.val r' hr')
        (glLocalComponent_of_rational K (m * l) q₀.val _ hq₀)
        Δ (hΔ r' hreg).1 (hΔ r' hreg).2 hΔarch f φ floc φloc hf hφ hfc hfcs hφc hφcs hmatch' hunit
        μr d₀.centralizer hm νr hνr d₀.orbital d₀.orbital_compatible hω₀
    · have hqnr : ¬ IsRegularSemisimple q' := by
        intro hqreg
        apply hreg
        apply (isRegularSemisimple_conj_iff y _).mp
        rwa [mul_assoc, hy, ← mul_assoc, inv_mul_cancel, one_mul]
      have hfr : orbitalIntegral r νr fOne = 0 := by
        refine orbitalIntegral_eq_zero_of_forall r fOne (fun x => ?_) νr
        exact inductionAverage_zero_on_nonregular_orbit K L m hv₀ b TH iH hiH IH eH hcH
          TG iG hiG IG eG hcG hmp _ f floc hf hfsupport r.val x.val r' hr' hreg
      rw [hfr, mul_zero]
      split
      · rename_i hωq
        have hφq : weightedOrbitalIntegral ωOne q hωq νq φOne = 0 := by
          refine weightedOrbitalIntegral_eq_zero_of_forall q ωOne hωq φOne (fun x => ?_) νq
          exact glAverage_zero_on_nonregular_orbit K (m * l) hv₀ TG iG ⟨IG, inferInstance, ⟨eG⟩⟩
            _ φ φloc hφ hφsupport q.val x.val q' hq' hqnr
        simp only [hφq, mul_zero]
      · rw [mul_zero]
  · intro q hq q' hq' hell hoff hωq
    have hκq (z : G₁) (hz : z ∈ twistedCentralizer (MonoidHom.id G₁) q) :
        κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) z.val) = 1 := by
      apply Units.ext
      rw [← hω]
      exact congrArg Subtype.val (hωq z hz)
    obtain ⟨r', y, hy⟩ := hImage hσ b m κ hκ q q' hq'
      (isRegularElliptic_of_finite_place K (m * l) v q' hell) hκq
    exact (hoff r' y hy).elim

/-- Local transfer matching gives global weighted orbital-term matching for cyclic induction. -/
theorem generalLinearInductionGlobalMatching : GeneralLinearInductionGlobalMatchingStatement.{u} :=
  globalMatching_of_rationalImage exists_restrictionEmbedding_intertwiner

end Langlands.TraceFormula
