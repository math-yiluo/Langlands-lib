import Langlands.TraceFormula.CyclicInductionRationalData
import Langlands.TraceFormula.GeneralLinearBaseChangePlaceData
import Langlands.TraceFormula.WeilAdelicLocalCoordinates
import Langlands.TraceFormula.LocalTensorRationalDensity
import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement
import Langlands.TraceFormula.GlobalizationTensor
import Langlands.BaseChange.RegularSemisimpleOrbit

/-! # Agreement on rational orbits after regularizing one local factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme Langlands.BaseChange
open Langlands.JacquetLanglands Langlands.TraceFormula.AdelicGroupAutomorphism

universe u

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ}

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in
local notation "X" => AdelicGroupPoints L Hₘ
set_option hygiene false in
local notation "Y" => normOneSubgroup L Hₘ
set_option hygiene false in
local notation "P" => weilAdelicComparison K L m
set_option hygiene false in
local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph L m

variable (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ Hₘ)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
/-- The positive component of the split torus has trivial finite
localizations in the completed tensor coordinates. -/
theorem atPlace_weilComparison_symm_positivePointMap (hT : IsSplitTorus T.toGrp)
    (p : FinitePlace K) (a : intrinsicSubgroup L T) :
    atPlace K Wₘ (.inr p) ((P).symm (positivePointMap L Hₘ T i a)) = 1 := by
  let v := positivePointMap L Hₘ T i a
  let g := (P).symm v
  have hP : P g = v := (P).apply_symm_apply v
  have hv (w : FinitePlacesAbove L p) : GlobalizationTensor.finiteComponent L m w.1 (E v) = 1 := by
    rw [GlobalizationTensor.finiteComponent_adelicHomeomorph,
      atPlace_positivePointMap_finite L T i hT w.1 a, map_one]
    rfl
  apply (localPointsEquiv K L m (.inr p)).injective
  rw [map_one]
  apply (finiteTensorGLCoordinates K L p m).injective
  funext w
  have h := cyclicWeilAdelicMap_finiteProjection K L m p w g
  change GlobalizationTensor.finiteComponent L m w.1 (E (P g)) = _ at h
  rw [hP, hv w] at h
  rw [map_one]
  change Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L p w)
    (localPointsEquiv K L m (.inr p) (atPlace K Wₘ (.inr p) g)) = 1
  exact h.symm

set_option maxHeartbeats 1300000 in
/-- Replacing one finite factor by a function which agrees above a
regular lower conjugacy class preserves the averaged upper test on
all rational upper orbits restricting to that class. -/
def CyclicInductionAdelicOrbitAgreementStatement : Prop :=
  ∀ (b : Module.Basis (Fin d) K L) (p : FinitePlace K) (S : Finset (Place K)),
    IsSplitTorus T.toGrp →
  ∀ (U : (v : Place K) → Subgroup (PlaceGroupPoints K Wₘ v))
    (f g : X → ℂ) (locF locG : (v : Place K) → PlaceGroupPoints K Wₘ v → ℂ),
    IsAdelicFactorization (K := K) (G := Wₘ) S locF U (f ∘ P) → IsAdelicFactorization (K := K) (G := Wₘ) S locG U (g ∘ P) →
    (∀ v ∈ S, v ≠ Sum.inr p → locF v = locG v) →
  ∀ (q₀ : GeneralLinear (m * d) K), IsRegularSemisimple q₀ →
    let emb := algebraRestrictionEmbedding (localBasis K L b (.inr p)) m
    let δ₀ := Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (.inr p))) q₀
    (∀ (z : PlaceGroupPoints K Wₘ (.inr p)) (y : GeneralLinear (m * d) (placeCompletion K (.inr p))),
      emb (localPointsHomeomorph K L m (.inr p) z) = y⁻¹ * δ₀ * y → locF (.inr p) z = locG (.inr p) z) →
  ∀ (r : Y) (r' : GeneralLinear m L), E r.val = AdelicGL.rational L m r' →
    (restrictionEmbedding b m r').val.charpoly = q₀.val.charpoly →
  ∀ (x : Y) (ρ : Measure (intrinsicSubgroup L T)),
    (∫ a, f (positivePointMap L Hₘ T i a * (x⁻¹ * r * x : Y).val) ∂ρ) =
      ∫ a, g (positivePointMap L Hₘ T i a * (x⁻¹ * r * x : Y).val) ∂ρ

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Localize the rational similarity on the lower side. At the changed
place, conjugation of the rational element is the only change in its
coordinate under the positive translate. -/
theorem cyclicInductionAdelicOrbitAgreement :
    CyclicInductionAdelicOrbitAgreementStatement (K := K) (m := m) (d := d) T i := by
  intro b p S hT U f g locF locG hf hg hloc q₀ hreg emb δ₀ hkeep r r' hr hc x ρ
  classical
  obtain ⟨y, hy⟩ := exists_matrix_conj_of_charpoly_eq_of_separable
    q₀.val (restrictionEmbedding b m r').val hreg hc
  have hy' : y * q₀ * y⁻¹ = restrictionEmbedding b m r' := Units.ext hy
  let proj (v : Place K) := (atPlace K Wₘ v).toMonoidHom.comp (P).symm.toMonoidHom
  let z := localPointsHomeomorph K L m (.inr p) (proj (.inr p) x.val)
  let Mp : GeneralLinear (m * d) K →* GeneralLinear (m * d) (placeCompletion K (.inr p)) :=
    Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K (.inr p)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  let k := positivePointMap L Hₘ T i a * (x⁻¹ * r * x : Y).val
  have hk : P ((P).symm k) = k := (P).apply_symm_apply k
  have hval :
      localPointsHomeomorph K L m (.inr p) (atPlace K Wₘ (.inr p) ((P).symm k)) =
        z⁻¹ * localRational K L m (.inr p) r' * z := by
    change localPointsHomeomorph K L m (.inr p)
      (proj (.inr p) (positivePointMap L Hₘ T i a * (x.val⁻¹ * r.val * x.val))) = _
    have ha : proj (.inr p) (positivePointMap L Hₘ T i a) = 1 :=
      atPlace_weilComparison_symm_positivePointMap T i hT p a
    simp only [map_mul, ha, one_mul, map_inv]
    rw [show localPointsHomeomorph K L m (.inr p) (proj (.inr p) r.val) = _ from
      weilLocalComponent_of_rational K L m r.val r' hr (.inr p)]
  have hemb : emb (localPointsHomeomorph K L m (.inr p) (atPlace K Wₘ (.inr p) ((P).symm k))) =
      ((Mp y)⁻¹ * emb z)⁻¹ * δ₀ * ((Mp y)⁻¹ * emb z) := by
    rw [hval, map_mul, map_mul, map_inv]
    change (emb z)⁻¹ * (algebraRestrictionEmbedding (localBasis K L b (.inr p)) m
      (localRational K L m (.inr p) r')) * emb z = _
    rw [algebraRestrictionEmbedding_localRational, ← hy', map_mul, map_mul, map_inv]
    change (emb z)⁻¹ * (Mp y * δ₀ * (Mp y)⁻¹) * emb z = _
    group
  change f k = g k
  rw [← hk]
  change (f ∘ P) ((P).symm k) = (g ∘ P) ((P).symm k)
  rw [hf, hg]
  simp only [Set.indicator]
  split_ifs <;> try rfl
  apply Finset.prod_congr rfl
  intro v hv
  by_cases h : v = Sum.inr p
  · subst v
    exact hkeep _ _ hemb
  · rw [hloc v hv h]

end Langlands.TraceFormula
