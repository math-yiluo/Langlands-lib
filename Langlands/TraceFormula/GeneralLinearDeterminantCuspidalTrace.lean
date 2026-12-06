import Langlands.Automorphic.FiniteLocalDeterminantTwist
import Langlands.Global.ArchimedeanCharacterSmoothness
import Langlands.Global.GeneralLinearLocalInclusionComparison
import Langlands.Global.HeckeCharacterFiniteOrder
import Langlands.TraceFormula.GeneralLinearDeterminantTraceWeight
import Langlands.TraceFormula.RestrictedCuspidalCharacterTrace

/-! # The factored determinant-weighted trace on a general-linear cuspidal summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis

namespace Langlands.TraceFormula

universe u

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
local notation "A" => AdelicGroupPoints F G
set_option hygiene false in
local notation "ω" => (adelicUnitaryDeterminant F n χ hχ).toMonoidHom

local instance determinantCuspidalAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance determinantCuspidalSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- A finite-order Hecke weight has open kernel on the full adelic matrix group. -/
theorem isOpen_ker_adelicUnitaryDeterminant :
    IsOpen ((Circle.toUnits.comp ω).ker : Set A) := by
  have heq : ((Circle.toUnits.comp ω).ker : Set A) =
      (fun a : A => (ω a : ℂ)) ⁻¹' {1} := by
    ext a
    change Circle.toUnits (ω a) = 1 ↔ (ω a : ℂ) = 1
    exact ⟨congrArg Units.val, fun h => Units.ext h⟩
  rw [heq]
  exact ((hχ.isLocallyConstant_determinant n).comp_continuous
    (GeneralLinearGroupPoints.adelicHomeomorph F n).continuous).isOpen_fiber 1

/-- A trivial archimedean Hecke component gives a trivial archimedean determinant weight. -/
theorem adelicUnitaryDeterminant_ofInfinite_eq_one
    (hInf : χ.HasPrescribedInfinityComponent 1) (a : InfiniteAdelicGroupPoints F G) :
    ω (ofInfinite F G a) = 1 := by
  apply Circle.coe_injective
  change (χ.onIdeles (AdelicGL.determinant F n
    (GeneralLinearGroupPoints.adelicHomeomorph F n (ofInfinite F G a))) : ℂ) = 1
  rw [GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite, AdelicGL.determinant_ofInfinite]
  change (χ.atInfinity (Matrix.GeneralLinearGroup.det
    (GeneralLinearGroupPoints.infiniteHomeomorph F n a)) : ℂ) = 1
  rw [show χ.atInfinity = 1 from hInf]
  rfl

/-- The finite-place restriction is the determinant character in local matrix coordinates. -/
theorem adelicUnitaryDeterminant_ofPlace (p : FinitePlace F) (a : PlaceGroupPoints F G (.inr p)) :
    (ω (ofPlace F G (.inr p) a) : ℂ) =
      (χ.finiteLocalDeterminant n p (localGLHomeomorph F n (.inr p) a) : ℂ) := by
  change (χ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph F n
    (ofPlace F G (.inr p) a)) : ℂ) = _
  rw [GeneralLinearGroupPoints.adelicHomeomorph_ofPlace F n]
  rfl

variable (hPD : ParabolicDynamicStatement.{u})
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "hΓ" => adelicUnitaryDeterminant_trivial_positiveRational F n χ hχ T i I e
set_option hygiene false in
local notation "hω" => (adelicUnitaryDeterminant F n χ hχ).continuous
set_option hygiene false in
local notation "hU" => adelicUnitaryDeterminant_trivial_radical F n χ hχ hPD
local notation "J" => groupSchemeCuspidalCharacterMultiplier F G hPD hG T i hi I e hc ω hΓ hω hU

set_option hygiene false in
local notation "Gv" p => PlaceGroupPoints F G (.inr p)

variable [∀ p : FinitePlace F, MeasurableSpace (Gv p)] [∀ p : FinitePlace F, BorelSpace (Gv p)]
  [∀ p : FinitePlace F, LocallyCompactSpace (Gv p)]
  [∀ p : FinitePlace F, TotallyDisconnectedSpace (Gv p)]
  (U : ∀ p : FinitePlace F, OpenSubgroup (Gv p))
  (m : ∀ p : FinitePlace F, Measure (Gv p)) [∀ p, (m p).IsHaarMeasure]
  (mInf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure A) [ν.IsHaarMeasure]

/-- The determinant-weighted trace factors on every fixed irreducible cuspidal summand. -/
def GeneralLinearDeterminantCuspidalTraceFactorization : Prop :=
  ∀ (P : Submodule ℂ S) [CompleteSpace P], IsIrreducibleClosedSummand π P →
    P.map (J).toLinearEquiv.toLinearMap = P →
      ∀ C : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P,
        RestrictedCuspidalCharacterTraceFactorization F G hPD hG T i hi I e hc U m mInf ν P C ω J

set_option maxHeartbeats 2000000 in
theorem generalLinearDeterminantCuspidalTraceFactorization [mInf.IsHaarMeasure]
    (hInf : χ.HasPrescribedInfinityComponent 1)
    (hUc : ∀ p, IsCompact (U p : Set (Gv p)))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : A, ∀ᶠ p in Filter.cofinite, atPlace F G (.inr p) a ∈ U p) :
    GeneralLinearDeterminantCuspidalTraceFactorization F n χ hχ hPD T i hi I e hc U m mInf ν := by
  intro P _ hP hJP C
  apply restrictedCuspidalCharacterTraceFactorization F G hPD hG T i hi I e hc U m mInf ν P C ω J
    hP hJP
  · exact groupSchemeCuspidalCharacterMultiplier_covariance F G hPD hG T i hi I e hc ω hΓ hω hU
  · exact isOpen_ker_adelicUnitaryDeterminant F n χ hχ
  · exact adelicUnitaryDeterminant_ofInfinite_eq_one F n χ hχ hInf
  · exact hUc
  · exact hint
  · exact hev

end Langlands.TraceFormula
