import Langlands.TraceFormula.AdelicRegularCentralizer
import Langlands.TraceFormula.GeneralLinearEllipticCentralizerProof
import Langlands.TraceFormula.NormOnePositiveCalibration

/-! # Nonzero calibration traces for regular elliptic rational classes of GL_n -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global AdelicGroupPoints PositiveRealTorus Langlands.GroupScheme
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.QuotientIntegration
open AdelicGroupAutomorphism

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

set_option maxRecDepth 4300
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type u) [Field K] [NumberField K] (n : ℕ) (v : FinitePlace K)

local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
local notation "A" => AdelicGroupPoints K GLₙ
local notation "H" => normOneSubgroup K GLₙ
local notation "M" => PlaceGroupPoints K GLₙ (Sum.inr v)

/-- For a rational `GL_n` point regular elliptic at a finite place, positivity of
the exterior and nonvanishing of the local orbital integral imply that an
isolated trace is nonzero. -/
def GeneralLinearPositiveCalibrationStatement
    (torus : CommGroupScheme (Spec (CommRingCat.of K))) (inc : torus.toGrp ⟶ GLₙ)
    (injective : Function.Injective (characterRestrict inc))
    [(characterRestrict inc).range.FiniteIndex]
    (index : Type u) [Fintype index] (iso : torus.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) index)
    (central : IsCentral inc) : Prop :=
  let μH : Measure H := Measure.haar
  let R := rationalNormOneSubgroup K GLₙ
  let θ := (normOneAut K (1 : Aut GLₙ)).toMonoidHom
  let θv := (GLₙ).affinePointsTarget (1 : Aut GLₙ).asIso.hom (placeCompletion K (.inr v))
  let split := normOneFinitePlaceDecomposition K GLₙ v torus inc injective index iso central
  let positiveHaar := normalizedPositiveHaarMeasure K GLₙ torus inc injective index iso central
  ∀ [MeasurableSpace M] [BorelSpace M] [μH.IsMulRightInvariant] (r : R),
    IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n ((r : H) : A)))) →
    let localElement := (split.symm (r : H)).1
    let Cv := twistedCentralizer θv localElement
    ∀ (μv : Measure M) [μv.IsHaarMeasure]
      (μCv : Measure Cv) [μCv.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μCv]
      [μCv.IsOpenPosMeasure] (νv : Measure (LeftQuotient Cv)),
    IsCompatible Cv μv μCv νv →
    ∀ (f : C_c(A, ℂ)) (fv : M → ℂ) (fw : A → ℂ),
    (∀ z, f z = fv (atPlace K GLₙ (.inr v) z) * fw z) →
    (∀ z x, fw (z * finitePlacePointInclusion K GLₙ v x) = fw z) →
    Continuous fv →
    (∀ z, 0 ≤ (fw z).re) →
    (∃ shift : intrinsicSubgroup K torus,
      0 < (fw (positivePointMap K GLₙ torus inc shift * ((r : H) : A))).re) →
    twistedOrbitalIntegral θv localElement νv fv ≠ 0 →
    ∀ trace : ℂ,
      (∀ d : TwistedGeometricMeasures R θ (r : H) μH,
        trace = d.term (normOnePositiveAverage K GLₙ torus inc positiveHaar f)) →
      trace ≠ 0

set_option maxHeartbeats 6000000 in
theorem generalLinearPositiveCalibration
    (torus : CommGroupScheme (Spec (CommRingCat.of K))) (inc : torus.toGrp ⟶ GLₙ)
    (injective : Function.Injective (characterRestrict inc))
    [(characterRestrict inc).range.FiniteIndex]
    (index : Type u) [Fintype index] (iso : torus.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) index)
    (central : IsCentral inc) :
    GeneralLinearPositiveCalibrationStatement K n v torus inc injective index iso central := by
  unfold GeneralLinearPositiveCalibrationStatement
  intro μH R θ θv split positiveHaar _ _ _ r hEll localElement Cv μv _ μCv _ _ _ νv hν
    f fv fw hFact hInvariant hfv hNonneg hExtPos hLoc trace hTrace
  have hθ : θ = MonoidHom.id H := by
    apply MonoidHom.ext
    intro x
    exact Subtype.ext (adelicAut_one_apply K (x : A))
  have hComm : ∀ x y : twistedCentralizer θ (r : H), x * y = y * x := by
    rw [hθ]
    exact generalLinearRegularCentralizerCommutative K n v r hEll
  let tensor : A → ℂ := fun z => fv (atPlace K GLₙ (.inr v) z) * fw z
  have hTensor : ⇑f = tensor := funext hFact
  have hCont : Continuous tensor := hTensor ▸ f.continuous
  have hSupp : HasCompactSupport tensor := hTensor ▸ f.hasCompactSupport
  have hCalibration := normOnePositiveCalibration K GLₙ torus inc injective index iso central v
  refine hCalibration (1 : Aut GLₙ) (Category.comp_id inc) r hComm μv μCv νv hν
    fv fw hInvariant hfv hCont hSupp hNonneg hExtPos hLoc ?_ trace ?_
  · let fPos : C_c(A, ℂ) :=
      ⟨⟨fun z => star (fv (atPlace K GLₙ (.inr v) z)) * f z,
        (continuous_star.comp (hfv.comp (atPlace K GLₙ (.inr v)).continuous)).mul f.continuous⟩,
        f.hasCompactSupport.mul_left⟩
    have hPos : ⇑fPos = fun z : A =>
        Complex.ofReal (Complex.normSq (fv (atPlace K GLₙ (.inr v) z))) * fw z := by
      funext z
      change star (fv (atPlace K GLₙ (.inr v) z)) * f z = _
      simp only [hFact z, ← mul_assoc, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.sq_norm]
    let avg := globalizationNormOneAverage K GLₙ torus inc injective index iso central fPos
    have hAvg : normOnePositiveAverage K GLₙ torus inc positiveHaar
        (fun z => Complex.ofReal (Complex.normSq (fv (atPlace K GLₙ (.inr v) z))) * fw z) =
          ⇑avg := by
      rw [← hPos]
      rfl
    rw [hAvg, show (normOneAut K (1 : Aut GLₙ)).toMonoidHom = MonoidHom.id H from hθ]
    intro d
    let := d.rightInvariant
    let := d.finiteOnCompacts
    let := d.openPos
    have hAnalytic := generalLinearEllipticCentralizer K n v r hEll d.centralizer d.orbital
      d.rational d.orbital_compatible d.rational_compatible
    exact ⟨hAnalytic.1, hAnalytic.2 avg avg.continuous avg.hasCompactSupport⟩
  · intro d
    simpa only [hTensor] using hTrace d

end Langlands.TraceFormula
