import Langlands.TraceFormula.GeometricTraceNoncancellation
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaStatement
import Langlands.TraceFormula.AdelicRegularCentralizer
import Langlands.TraceFormula.WeightedOrbitalFullFactor
import Langlands.BaseChange.CyclicInductionGaloisConjugacy
import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement

/-! # Nonvanishing of the selecting trace on an isolated restriction class -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions

universe u

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K L : Type u} [Field K] [Field L] [NumberField L] [Algebra K L] {m d : ℕ}

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "A" => AdelicGroupPoints L GLₘ
set_option hygiene false in
local notation "H" => normOneSubgroup L GLₘ
set_option hygiene false in
local notation "RΓ" => rationalNormOneSubgroup L GLₘ
set_option hygiene false in
local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph L m

variable (b : Module.Basis (Fin d) K L)
  (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ GLₘ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I)
  (hc : IsCentral i)

set_option hygiene false in
local notation "α" => normalizedPositiveHaarMeasure L GLₘ T i hi I e hc
set_option hygiene false in
local notation "D[" r "]" => TwistedGeometricMeasures RΓ (MonoidHom.id H) r Measure.haar

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
/-- The selecting test admits an ordinary geometric expansion. Its
contributing rational orbits have one regular lower characteristic
polynomial. On all upper rational orbits with this lower polynomial the
averaged test agrees with the averaged comparison test, whose geometric
terms have one fixed value. One nonzero upper orbital term then gives a
nonzero selecting trace. -/
def CyclicInductionIsolatedTraceNonvanishingStatement : Prop :=
  ∀ [(Measure.haar : Measure H).IsMulRightInvariant]
    (w : FinitePlace L) (f g : A → ℂ) (hf : Integrable f (Measure.haar : Measure A)),
    GeneralLinearSimpleTraceExpansion L m T i hi I e hc w f hf →
    let fOne : H → ℂ := fun x => ∫ a, f (positivePointMap L GLₘ T i a * x.val) ∂α
    let gOne : H → ℂ := fun x => ∫ a, g (positivePointMap L GLₘ T i a * x.val) ∂α
    ∀ (q₀ : GeneralLinear (m * d) K), IsRegularSemisimple q₀ → ∀ z : ℂ,
    (∀ (r : RΓ) (r' : GeneralLinear m L),
      E r.val.val = AdelicGL.rational L m r' →
      (∃ x : H, fOne (x⁻¹ * r.val * x) ≠ 0) →
        (restrictionEmbedding b m r').val.charpoly = q₀.val.charpoly) →
    (∀ (r : RΓ) (r' : GeneralLinear m L),
      E r.val.val = AdelicGL.rational L m r' →
      (restrictionEmbedding b m r').val.charpoly = q₀.val.charpoly →
      ∀ x : H, fOne (x⁻¹ * r.val * x) = gOne (x⁻¹ * r.val * x)) →
    (∀ (r : RΓ) (r' : GeneralLinear m L) (y : GeneralLinear (m * d) K),
      E r.val.val = AdelicGL.rational L m r' →
      restrictionEmbedding b m r' * y = y * q₀ →
      ∀ data : D[r.val], data.term gOne = z) →
    ∀ (r₀ : RΓ) (data₀ : D[r₀.val]), data₀.term fOne ≠ 0 →
      operatorTrace (haarQuotientL2IntegratedAction L GLₘ T i hi I e hc Measure.haar f hf) ≠ 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every surviving upper rational representative restricts to a
conjugate of the same regular lower representative. Apply geometric
noncancellation to the ordinary expansion. -/
theorem cyclicInductionIsolatedTraceNonvanishing :
    CyclicInductionIsolatedTraceNonvanishingStatement b T i hi I e hc := by
  intro _ w f g hf hsimple fOne gOne q₀ hq₀ z hiso heq hterm r₀ d₀ h₀
  classical
  obtain ⟨_, n, r, _, hEll, hcover, hTrace⟩ := hsimple
  let : DiscreteTopology RΓ := SetLike.isDiscrete_iff_discreteTopology.mp
    (isDiscrete_rationalNormOneSubgroup L GLₘ)
  apply geometricTraceNoncancellation (Γ := RΓ) (θ := MonoidHom.id H) (μG := Measure.haar)
    continuous_id fOne z _ r ?_ ?_ ?_ ?_ r₀ d₀ h₀
  · intro q hq
    exact hcover q.val q.property hq
  · intro j
    exact nonempty_twistedGeometricMeasures_of_commutative
      (isDiscrete_rationalNormOneSubgroup L GLₘ) continuous_id
      (generalLinearRegularCentralizerCommutative L m w (r j) (hEll j))
  · intro data
    let _ := fun j => (data j).rightInvariant
    let _ := fun j => (data j).finiteOnCompacts
    let _ := fun j => (data j).openPos
    exact (hTrace (fun j => (data j).centralizer) (fun j => (data j).orbital) (fun j => (data j).rational)
      (fun j => (data j).orbital_compatible) (fun j => (data j).rational_compatible)).2.2
  · intro j data hj
    let q := r j
    have hRat : q.val.val ∈ rationalSubgroup L GLₘ :=
      (rationalNormOneSubgroupInclusion L GLₘ q).property
    obtain ⟨rRat, hrRat⟩ := hRat
    let r' := GeneralLinearGroupPoints.rationalEquiv L m rRat
    have hr' : E q.val.val = AdelicGL.rational L m r' := by
      rw [← hrRat, GeneralLinearGroupPoints.adelicHomeomorph_rational]
    have hjO : twistedOrbitalIntegral (MonoidHom.id H) q.val data.orbital fOne ≠ 0 :=
      right_ne_zero_of_mul hj
    have horbit := exists_twistedOrbit_ne_zero_of_twistedOrbitalIntegral_ne_zero data.orbital fOne hjO
    have hp := hiso q r' hr' horbit
    obtain ⟨y, hy⟩ := exists_matrix_conj_of_charpoly_eq_of_separable
      q₀.val (restrictionEmbedding b m r').val hq₀ hp
    have hy' : y * q₀ * y⁻¹ = restrictionEmbedding b m r' := Units.ext hy
    have hy'' : restrictionEmbedding b m r' * y = y * q₀ := by
      rw [← hy', mul_assoc _ y⁻¹ y, inv_mul_cancel, mul_one]
    have hO : orbitalIntegral q.val data.orbital fOne = orbitalIntegral q.val data.orbital gOne :=
      orbitalIntegral_congr_conj _ _ (heq q r' hr' hp)
    exact (congrArg (fun x => ((data.rational Set.univ).toReal : ℂ) * x) hO).trans
      (hterm q r' y hr' hy'' data)

end Langlands.TraceFormula
