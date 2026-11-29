import Langlands.TraceFormula.RationalLocalModelCoordinates
import Langlands.BaseChange.CalibratedLocalConcordanceTransport
import Langlands.TraceFormula.CyclicAdelicTests

/-! # Transport of a calibrated orbital comparison at a rational pair -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.BaseChange AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [Field L] [NumberField K]
  [Algebra K L] [FiniteDimensional K L] (v₀ : FinitePlace K) (n : ℕ)

local notation "A" => FiniteCompletion K v₀
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v₀)
local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "MG" => PlaceGroupPoints K G (Sum.inr v₀)
local notation "MW" => PlaceGroupPoints K W (Sum.inr v₀)

private def orbitalComparison [MeasurableSpace MG] [BorelSpace MG] [MeasurableSpace MW] [BorelSpace MW]
    (θG : MG →* MG) (θW : MW →* MW) (lowerMeasure : Measure MG) (upperMeasure : Measure MW)
    (fG : Bool → MG → ℂ) (fW : Bool → MW → ℂ) (yG : MG) (yW : MW) : Prop :=
  let CG := twistedCentralizer θG yG
  let CW := twistedCentralizer θW yW
  ∀ (ηG : Measure CG) [ηG.IsHaarMeasure] [ηG.IsMulRightInvariant]
    (ηW : Measure CW) [ηW.IsHaarMeasure] [ηW.IsMulRightInvariant]
    (νG : Measure (LeftQuotient CG)) (νW : Measure (LeftQuotient CW)),
    IsCompatible CG lowerMeasure ηG νG → IsCompatible CW upperMeasure ηW νW →
    let OG (j : Bool) := twistedOrbitalIntegral θG yG νG (fG j)
    let OW (j : Bool) := twistedOrbitalIntegral θW yW νW (fW j)
    OW false = OG false → OW true = OG true

/-- At the finite projections of the two rational norm-one points, the
calibrated orbital comparison in scheme-valued local coordinates gives
pointwise concordance in the supplied matrix models. -/
def RationalCalibrationTransportStatement : Prop :=
  ∀ (σK : L ≃ₐ[K] L) (F : Type v) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (E : Type w) [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    (σ : E ≃ₐ[F] E) (degree : ℕ)
    [MeasurableSpace (Langlands.GeneralLinear n F)] [BorelSpace (Langlands.GeneralLinear n F)]
    [MeasurableSpace (Langlands.GeneralLinear n E)] [BorelSpace (Langlands.GeneralLinear n E)]
    [MeasurableSpace MG] [BorelSpace MG] [MeasurableSpace MW] [BorelSpace MW],
    ∀ (eF : A ≃+* F) (eE : B ≃+* E)
      (hF : Continuous eF) (hF' : Continuous eF.symm) (hE : Continuous eE) (hE' : Continuous eE.symm),
    (∀ x, eE (localGalois K L σK (.inr v₀) x) = σ (eE x)) →
    ∀ (gamma : Langlands.GeneralLinear n K) (delta : Langlands.GeneralLinear n L)
      (μF : Measure (Langlands.GeneralLinear n F)) (μE : Measure (Langlands.GeneralLinear n E))
      (testF : Bool → Langlands.GeneralLinear n F → ℂ) (testE : Bool → Langlands.GeneralLinear n E → ℂ),
    let xF := generalLinearRingEquiv eF hF hF' (Matrix.GeneralLinearGroup.map (algebraMap K A) gamma)
    let xE := generalLinearRingEquiv eE hE hE'
      (Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr v₀)).toRingHom delta)
    ConcordAt σ degree μF μE (testE false) (testF false) xE xF →
    let ordinary := ordinaryLocalModelCoordinates K n v₀ eF hF hF'
    let twisted := twistedLocalModelCoordinates K L n v₀ eE hE hE'
    let θG := placeOne K G v₀
    let θW := (W).affinePointsTarget (unitGaloisAut K L G σK).asIso.hom (placeCompletion K (.inr v₀))
    let rG := rationalNormOne K G ((GeneralLinearGroupPoints.rationalEquiv K n).symm gamma)
    let rW := rationalNormOne K W ((rationalWeilGLEquiv K L n).symm delta)
    let yG := normOneFinitePlaceProjection K G v₀ rG
    let yW := normOneFinitePlaceProjection K W v₀ rW
    orbitalComparison K L v₀ n θG θW (μF.map ordinary.symm) (μE.map twisted.symm)
      (fun j => testF j ∘ ordinary) (fun j => testE j ∘ twisted) yG yW →
    ConcordAt σ degree μF μE (testE true) (testF true) xE xF

theorem rationalCalibrationTransport :
    RationalCalibrationTransportStatement.{u, v, w} K L v₀ n := by
  intro σK F _ _ _ E _ _ _ _ σ degree _ _ _ _ _ _ _ _ eF eE hF hF' hE hE' hTwist
    gamma delta μF μE testF testE xF xE hCalibration ordinary twisted θG θW rG rW yG yW hCompare
  obtain ⟨hOne, hLocalTwist, hAtG, hAtW⟩ := rationalLocalModelCoordinates K L σK n v₀
    F E σ eF eE hF hF' hE hE' hTwist
  have hyG : ordinary.symm xF = yG := hAtG gamma
  have hyW : twisted.symm xE = yW := hAtW delta
  have hCompare' : orbitalComparison K L v₀ n θG θW (μF.map ordinary.symm) (μE.map twisted.symm)
      (fun j => testF j ∘ ordinary) (fun j => testE j ∘ twisted) (ordinary.symm xF) (twisted.symm xE) := by
    rwa [hyG, hyW]
  exact calibratedLocalConcordanceTransport F E σ degree n MG MW ordinary.symm twisted.symm
    θG θW hOne hLocalTwist μF μE xF xE testF testE hCalibration hCompare'

end Langlands.TraceFormula
