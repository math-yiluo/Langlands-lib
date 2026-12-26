import Langlands.TraceFormula.Ordinary.MeasuredGLTwoExchange
import Langlands.Stabilization.Spectral.GLTwoFamilyProof
import Langlands.Stabilization.Spectral.GLTwoCoefficientProof
import Langlands.Stabilization.Spectral.LeviHeightActionProof

/-! # The rational GL₂ exchange and the difference of spectral coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.RationalGLTwo

open TwistedDiscrete TwistedDiscrete.ProperLevi

/-- The measured opposite Borels of the rational split group. -/
def pair : GLTwoBorels := MeasuredGLTwo.borels glTwoFamily.{0}

variable {n : ℕ} (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (frame : ArchCartanFrame ℚ GLTwo.G pair.D.hsmooth)

/-- The induction data and the ordinary family for these height and Cartan coordinates. -/
def data : DiscreteData.{0} ℚ GLTwo.G :=
  MeasuredGLTwo.data glTwoFamily e leviHeightAction glTwoCoefficient frame

local notation "D₀" => data e frame
local notation "N" => normOneSubgroup ℚ GLTwo.G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ GLTwo.G

/-- The class of the exchange matrix on the diagonal Levi. -/
def index : (D₀).Pair :=
  MeasuredGLTwo.exchangeIndex glTwoFamily e leviHeightAction glTwoCoefficient frame

local notation "j₀" => index e frame

theorem index_eq (i : (D₀).Pair) : i = j₀ :=
  MeasuredGLTwo.index_eq glTwoFamily e leviHeightAction glTwoCoefficient frame i

/-- Both factors of the weight on the actual parabolic and height quotient. -/
theorem factors (i : (D₀).Pair) :
    weylOrder Γ ((D₀).levi i.1).MF = 2 ∧ ((D₀).levi i.1).det 1 = 0 ∧
    ((D₀).levi i.1).classDet i.2.val = -2 ∧
    ((D₀).levi i.1).coefficient i.2.val = 1 / 4 := by
  rw [index_eq e frame i]
  have h := MeasuredGLTwo.exchange_calculation glTwoFamily.{0} e leviHeightAction glTwoCoefficient
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.choose_spec.1,
    MeasuredGLTwo.weight glTwoFamily e leviHeightAction glTwoCoefficient frame⟩

/-- The proper term with the intertwiner but before multiplication by the weight. -/
def exchange : TraceTerm.{0,0} N := (D₀).terms.properTerm j₀

local notation "T" => exchange e frame
local notation "dn" => ordinaryDatum.fibreHaar pair.D.hG e

theorem intertwiner (x : ((D₀).geometry.P (j₀).1).Space) :
    (T).U x = (D₀).terms.standard j₀ ((D₀).terms.transfer j₀ x) := rfl

/-- The proper contribution to the ordinary coefficient, obtained by subtracting
the coefficient of the regular action on the automorphic quotient. -/
def correction (π : UnitaryClass.{0,0} N) : ℂ :=
  (D₀).aDisc π - (mainTerm pair.D.hG).coefficient π

theorem correction_eq (π : UnitaryClass.{0,0} N) :
    correction e frame π = 1 / 4 * (T).coefficient π := by
  exact sub_eq_iff_eq_add'.mpr
    (MeasuredGLTwo.aDisc glTwoFamily e leviHeightAction glTwoCoefficient frame π)

theorem correction_ne_zero (π : UnitaryClass.{0,0} N) :
    correction e frame π ≠ 0 ↔ (T).coefficient π ≠ 0 := by
  rw [correction_eq, mul_ne_zero_iff]
  exact and_iff_right (by norm_num)

/-- Characterization on the actual isotypic parts, including vanishing caused
by a zero trace on multiplicity space. -/
theorem correction_support (π : UnitaryClass.{0,0} N) :
    correction e frame π ≠ 0 ↔ ∃ i : (T).Part, (T).classOf i = π ∧
      ((T).model i).multiplicityTrace (T).U (T).commute ≠ 0 := by
  rw [correction_ne_zero]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := show π ∈ Set.range (T).classOf from
      by_contra fun hn => h ((T).coefficient_zero hn)
    exact ⟨i, rfl, by rwa [← TraceTerm.coefficient_classOf]⟩
  · rintro ⟨i, rfl, hi⟩
    rwa [TraceTerm.coefficient_classOf]

variable (B : TestCompacts ℚ GLTwo.G) (hB : MeasuredGLTwo.standardCompacts.K = B.K)
    (s : Set (UnitaryClass.{0,0} (normOneSubgroup ℚ GLTwo.G))) (g : B.normOne)

include hB

theorem traceClass : IsTraceClass ((T).compression s dn g.val) :=
  MeasuredGLTwo.exchange_traceClass glTwoFamily e leviHeightAction glTwoCoefficient frame B hB s g

/-- No estimate on the ambient discrete spectrum is needed for the series
of differences, even for an arbitrary selection of isotypic parts. -/
theorem expansion :
    (∀ π : s, correction e frame π ≠ 0 → π.val.Traceable dn g.val) ∧
    HasSum (fun π : s => correction e frame π * π.val.character dn g.val)
      (1 / 4 * (T).trace s dn g.val) := by
  obtain ⟨ht, hs⟩ := (T).expansion s dn g.val (traceClass e frame B hB s g)
  refine ⟨fun π h => ht π ((correction_ne_zero e frame π).mp h), ?_⟩
  refine (hs.mul_left (1 / 4 : ℂ)).congr_fun fun π => ?_
  rw [correction_eq, mul_assoc]

end Langlands.TraceFormula.Ordinary.RationalGLTwo
