import Langlands.TraceFormula.CyclicInductionGlobalCentralizer
import Langlands.TraceFormula.CyclicInductionLocalCentralizer
import Langlands.TraceFormula.AdelicFactorizationGeometry
import Langlands.TraceFormula.AdelicRegularCentralizer

/-!
# Rational local components and regular support for cyclic induction

The local components of a rational point are obtained by scalar extension. At a retained finite
place, the support of a regular local factor forces the rational element, or its induced image,
to be regular semisimple whenever the averaged orbital integrand is nonzero.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.QuotientIntegration

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

local instance rationalInductionIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance rationalInductionSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ
set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m : ℕ)

theorem weilLocalComponent_of_rational (r : AdelicGroupPoints L Hₘ) (r' : GL (Fin m) L)
    (hr : GeneralLinearGroupPoints.adelicHomeomorph L m r = AdelicGL.rational L m r')
    (i : Place K) :
    localPointsHomeomorph K L m i
        (atPlace K Wₘ i ((weilAdelicComparison K L m).symm r)) = localRational K L m i r' := by
  have h := generalLinearWeilAdelicLocalization K L m
    ((weilAdelicComparison K L m).symm r) i
  change Matrix.GeneralLinearGroup.map (placeRingHom K L i)
    (GeneralLinearGroupPoints.adelicHomeomorph L m
      (weilAdelicComparison K L m ((weilAdelicComparison K L m).symm r))) = _ at h
  rw [ContinuousMulEquiv.apply_symm_apply, hr, map_placeRingHom_rational] at h
  exact h.symm

omit [NumberField L] [Algebra K L] [FiniteDimensional K L] in
theorem glLocalComponent_of_rational (q : AdelicGroupPoints K GLₘ) (q' : GL (Fin m) K)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K m q = AdelicGL.rational K m q')
    (i : Place K) :
    localGLHomeomorph K m i (atPlace K GLₘ i q) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) q' := by
  change localGLEquiv K m i (atPlace K GLₘ i q) = _
  rw [← map_adeleProjection_adelicHomeomorph, hq]
  ext a b
  exact (adeleProjection K i).commutes (q' a b)

omit [NumberField L] [Algebra K L] [FiniteDimensional K L] in
private theorem regularSemisimple_of_localConjugate (i : Place K) (q' : GL (Fin m) K)
    (y : GL (Fin m) (placeCompletion K i))
    (h : IsRegularSemisimple
      (y⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) q' * y)) :
    IsRegularSemisimple q' := by
  have hsep := (isRegularSemisimple_conj_iff y _).mp h
  change ((q' : Matrix (Fin m) (Fin m) K).map
    (algebraMap K (placeCompletion K i))).charpoly.Separable at hsep
  rwa [Matrix.charpoly_map, Polynomial.separable_map] at hsep

omit [NumberField L] [Algebra K L] [FiniteDimensional K L] in
/-- The norm-one adelic centralizer of a regular semisimple rational element
is commutative. -/
theorem glNormOneCentralizer_comm_of_rational_regular
    (q : normOneSubgroup K GLₘ) (q' : GL (Fin m) K)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K m q.val = AdelicGL.rational K m q')
    (hreg : IsRegularSemisimple q')
    (x y : twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₘ)) q) :
    x * y = y * x := by
  let e := (GeneralLinearGroupPoints.adelicHomeomorph K m).toMonoidHom.comp
    (normOneSubgroup K GLₘ).subtype
  have he : Function.Injective e :=
    (GeneralLinearGroupPoints.adelicHomeomorph K m).injective.comp Subtype.val_injective
  have hcent (z : twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₘ)) q) :
      Commute (e z.val) (AdelicGL.rational K m q') := by
    rw [← hq]
    exact (show Commute z.val q from (mem_twistedCentralizer_id_iff q z.val).mp z.property).map e
  apply Subtype.ext
  apply he
  change e (x.val * y.val) = e (y.val * x.val)
  rw [map_mul, map_mul]
  exact adelicGL_commute_of_regular_rational_centralizer K m hreg (hcent x) (hcent y)

theorem rank_pos_of_isRegularElliptic {F : Type*} [Field F] {n : ℕ}
    {g : GL (Fin n) F} (h : IsRegularElliptic g) : 0 < n := by
  have hdeg := Irreducible.natDegree_pos h.2
  simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hdeg

section Support

variable {S : Finset (Place K)} {v₀ : FinitePlace K} (hv₀ : Sum.inr v₀ ∈ S)
include hv₀

omit [NumberField L] [Algebra K L] [FiniteDimensional K L] in
theorem glAverage_zero_on_nonregular_orbit
    (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ GLₘ)
    (hTG : IsSplitTorus TG.toGrp) (α : Measure (intrinsicSubgroup K TG))
    (φ : AdelicGroupPoints K GLₘ → ℂ) (φS : ∀ i, GeneralLinear m (placeCompletion K i) → ℂ)
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localGLHomeomorph K m i)
      (glIntegralFamily K m) φ)
    (hsupport : ∀ g, φS (.inr v₀) g ≠ 0 → IsRegularSemisimple g)
    (q x : AdelicGroupPoints K GLₘ) (q' : GL (Fin m) K)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K m q = AdelicGL.rational K m q')
    (hnr : ¬ IsRegularSemisimple q') :
    (∫ a, φ (positivePointMap K GLₘ TG iG a * (x⁻¹ * q * x)) ∂α) = 0 := by
  obtain ⟨outside, heq, _⟩ := hφ.exists_exterior K GLₘ hv₀
  have hz (a : intrinsicSubgroup K TG) :
      φ (positivePointMap K GLₘ TG iG a * (x⁻¹ * q * x)) = 0 := by
    rw [heq]
    apply mul_eq_zero_of_left _ _
    change φS (.inr v₀)
      (localGLHomeomorph K m (.inr v₀)
        (atPlace K GLₘ (.inr v₀) (positivePointMap K GLₘ TG iG a * (x⁻¹ * q * x)))) = 0
    simp only [map_mul, map_inv, atPlace_positivePointMap_finite K TG iG hTG, one_mul]
    rw [glLocalComponent_of_rational K m q q' hq]
    by_contra hn
    exact hnr (regularSemisimple_of_localConjugate K m (.inr v₀) q' _ (hsupport _ hn))
  simp only [hz, integral_zero]

variable {l : ℕ} (b : Module.Basis (Fin l) K L)
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH)
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG)

include hiH eH hcH hiG eG hcG in
set_option maxHeartbeats 1500000 in
theorem inductionAverage_zero_on_nonregular_orbit (hm : 0 < m)
    (α : Measure (intrinsicSubgroup L TH))
    (f : AdelicGroupPoints L Hₘ → ℂ)
    (fS : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localPointsHomeomorph K L m i)
      (localIntegralFamily K L m) (f ∘ weilAdelicComparison K L m))
    (hsupport : ∀ g, fS (.inr v₀) g ≠ 0 →
      IsRegularSemisimple (algebraRestrictionEmbedding (localBasis K L b (.inr v₀)) m g))
    (r x : AdelicGroupPoints L Hₘ) (r' : GL (Fin m) L)
    (hr : GeneralLinearGroupPoints.adelicHomeomorph L m r = AdelicGL.rational L m r')
    (hnr : ¬ IsRegularSemisimple (restrictionEmbedding b m r')) :
    (∫ a, f (positivePointMap L Hₘ TH iH a * (x⁻¹ * r * x)) ∂α) = 0 := by
  obtain ⟨outside, heq, _⟩ := hf.exists_exterior K Wₘ hv₀
  let P := weilAdelicComparison K L m
  let θ := adelicInduction K L b m
  let proj := (localGLEquiv K (m * l) (.inr v₀)).toMonoidHom.comp
    (atPlace K Gₘₗ (.inr v₀)).toMonoidHom
  have hrproj : proj (θ r) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (.inr v₀)))
        (restrictionEmbedding b m r') :=
    glLocalComponent_of_rational K (m * l) (θ r) _
      (adelicInduction_rational K L b m hr) _
  have hz (a : intrinsicSubgroup L TH) :
      f (positivePointMap L Hₘ TH iH a * (x⁻¹ * r * x)) = 0 := by
    let z := positivePointMap L Hₘ TH iH a * (x⁻¹ * r * x)
    have h := heq (P.symm z)
    change f (P (P.symm z)) = _ at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    change f z = 0
    rw [h]
    apply mul_eq_zero_of_left _ _
    change fS (.inr v₀) (localPointsEquiv K L m (.inr v₀)
      (atPlace K Wₘ (.inr v₀) (P.symm z))) = 0
    by_contra hn
    have hreg := hsupport _ hn
    have hloc := localGLEquiv_atPlace_adelicInduction K L b m (P.symm z) (.inr v₀)
    change proj (θ (P (P.symm z))) = _ at hloc
    rw [ContinuousMulEquiv.apply_symm_apply] at hloc
    rw [← hloc] at hreg
    have ht : proj (θ (positivePointMap L Hₘ TH iH a)) = 1 := by
      change localGLEquiv K (m * l) (.inr v₀) (atPlace K Gₘₗ (.inr v₀)
        (adelicInduction K L b m (positivePointMap L Hₘ TH iH a))) = 1
      rw [adelicInduction_positivePointMap b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm,
        atPlace_positivePointMap_finite K TG iG ⟨IG, inferInstance, ⟨eG⟩⟩, map_one]
    dsimp only [z] at hreg
    simp only [map_mul, map_inv, ht, one_mul, hrproj] at hreg
    exact hnr (regularSemisimple_of_localConjugate K (m * l) (.inr v₀) _ _ hreg)
  simp only [hz, integral_zero]

end Support

end Langlands.TraceFormula
