import Langlands.TraceFormula.GeneralLinearPositiveCalibration
import Langlands.TraceFormula.SingleOrbitCuspidalSmoothingTrace
import Langlands.TraceFormula.FinitePlaceExteriorPositivity
import Langlands.TraceFormula.GeneralLinearLocalOrbitalTransport

/-! # Nonvanishing of the ordinary tensor calibration trace -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration Langlands.Hecke
open Langlands.BaseChange Langlands.JacquetLanglands AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 430000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
local notation "A" => AdelicGroupPoints K G
local notation "H" => normOneSubgroup K G
local notation "R" => rationalNormOneSubgroup K G
local notation "Af" => FiniteAdelicGroupPoints K G
local notation "Ai" => InfiniteAdelicGroupPoints K G

private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : DecidableEq (Place K) := Classical.decEq _

/-- An isolated ordinary smoothing trace is nonzero when the cuspidal
finite factor has nonzero orbital integral and the exterior factors are
nonnegative everywhere and positive at the chosen rational point. -/
def OrdinaryTensorCalibrationTraceStatement : Prop :=
  ∀ (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure H).IsMulRightInvariant],
    let ambient : Measure A := Measure.haar
    ∀ (mInf : Measure Ai) [mInf.IsHaarMeasure]
      (mFin : Measure Af) [mFin.IsHaarMeasure]
      (hProd : MeasurePreserving (AdelicGroupPoints.split K G).symm (mInf.prod mFin) ambient)
      (a : Ai → ℂ) (ha : Continuous a) (hs : HasCompactSupport a)
      (level : OpenSubgroup Af) (hLevel : IsCompact (level : Set Af))
      (g : HeckeAlgebra mFin),
    (∀ x : level, ∀ y, g ((x : Af) * y) = g y) →
    (∀ x : level, ∀ y, g (y * (x : Af)) = g y) →
    let B := adelicSmoothingAction K G mInf mFin ambient hProd ha hs hPD hG T i hi I e hc
    let Tlevel := B (HeckeAlgebra.normalizedIndicator mFin level hLevel) 0
    IsTraceClass Tlevel →
    (∀ (P : ProperRationalParabolic G) (x y : A),
      ∫ b, adelicSmoothingWeight K G mInf a g 0 (x * (b : A) * y)
        ∂properParabolicHaarMeasure K G hPD hG P = 0) →
    let f := adelicSmoothingWeight K G mInf a g 1
    let ρ := normalizedPositiveHaarMeasure K G T i hi I e hc
    ∀ (vEll vCusp : FinitePlace K) (r : R),
    (∀ x ∈ tsupport f, IsRegularElliptic (FiniteAdelicGL.localProjection K n vEll
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x)))) →
    (∀ q : R, (∃ x : H, normOnePositiveAverage K G T i ρ f (x⁻¹ * (q : H) * x) ≠ 0) →
      IsTwistedConjugate R (MonoidHom.id H) (q : H) (r : H)) →
    IsRegularElliptic (FiniteAdelicGL.localProjection K n vCusp
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n ((r : H) : A)))) →
    ∀ (S : Finset (Place K)), (Sum.inr vCusp : Place K) ∈ S →
    ∀ (U : (j : Place K) → Subgroup (PlaceGroupPoints K G j))
      (loc : (j : Place K) → PlaceGroupPoints K G j → ℂ),
    IsAdelicFactorization K S loc U f →
    (∀ j ∈ S.erase (.inr vCusp), ∀ x, 0 ≤ (loc j x).re ∧ (loc j x).im = 0) →
    (∀ j ∈ S.erase (.inr vCusp), 0 < (loc j (atPlace K G j ((r : H) : A))).re) →
    (∀ j ∉ S, atPlace K G j ((r : H) : A) ∈ U j) →
    ∀ [MeasurableSpace (PlaceGroupPoints K G (.inr vCusp))]
      [BorelSpace (PlaceGroupPoints K G (.inr vCusp))],
    Continuous (loc (.inr vCusp)) →
    LocalOrbitalNonvanishingAt K G vCusp (normOneFinitePlaceProjection K G vCusp (r : H))
      (loc (.inr vCusp)) →
    operatorTrace (B g 0 * Tlevel) ≠ 0

theorem ordinaryTensorCalibrationTrace : OrdinaryTensorCalibrationTraceStatement K n := by
  classical
  intro hPD hG T i hi _ I _ e hc _ ambient mInf _ mFin _ hProd a ha hs level hLevel g hLeft hRight
    B Tlevel hTC hVan f ρ vEll vCusp r hEll hIso hEllCusp S hvCusp U loc hFact
    hNonneg hPos hOut _ _ hCont hLoc
  let outside := finitePlaceExteriorFactor K G vCusp S U loc
  obtain ⟨hInvariant, hExterior⟩ := adelicFinitePlaceExterior K G vCusp S U loc hvCusp
  obtain ⟨hOutsideNN, hOutsidePos⟩ := finitePlaceExteriorPositivity K G vCusp S U loc hNonneg
  let test : C_c(A, ℂ) := adelicSmoothingCompactTest K G mInf mFin ha hs g 1
  have hTest (x : A) : test x = f x := adelicSmoothingCompactTest_apply K G mInf mFin ha hs g 1 x
  obtain ⟨μv, hμv, μC, hμC, hμCR, hμCP, ν, hCompat, hOrbital⟩ := hLoc
  let := hμv
  let := hμC
  let := hμCR
  let := hμCP
  refine generalLinearPositiveCalibration K n vCusp T i hi I e hc
    r hEllCusp μv μC ν hCompat test (loc (.inr vCusp)) outside
    (fun x => (hTest x).trans (congrFun (hExterior f loc hFact (fun _ _ => rfl)) x))
    hInvariant hCont (fun x => (hOutsideNN x).1) ?_ hOrbital _ ?_
  · refine ⟨1, ?_⟩
    rw [map_one, one_mul]
    exact hOutsidePos _ hOut hPos
  · intro d
    have hId : (normOneAut K (1 : Aut G)).toMonoidHom = MonoidHom.id H := normOneOne_eq_id K G
    have h := generalLinearSingleOrbitSmoothingTrace K n hPD hG T i hi I e hc
      mInf mFin hProd a ha hs level hLevel g hLeft hRight hTC 0 hVan vEll hEll r
      (hId ▸ d) hIso
    simpa only [Nat.zero_add, pow_one, show (test : A → ℂ) = f from funext hTest, hId] using h.2

end Langlands.TraceFormula
