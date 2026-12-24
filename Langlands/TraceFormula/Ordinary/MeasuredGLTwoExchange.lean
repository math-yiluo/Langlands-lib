import Langlands.TraceFormula.Ordinary.MeasuredGLTwoProfiles
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoComponent
import Langlands.TraceFormula.Ordinary.FiniteTerm

/-! # The projected exchange distribution on rational GL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.MeasuredGLTwo

open TwistedDiscrete TwistedDiscrete.ProperLevi CentralFibre

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (A : CentralDatum ℚ GLTwo.G) (ha : ∀ z : A.principal, A.onKernel z.val = 1)
    [MeasurableSpace (LeftQuotient A.principal)] [BorelSpace (LeftQuotient A.principal)]
    (dq : Measure (LeftQuotient A.principal)) [IsProbabilityMeasure dq]
    (hr : ∀ z, MeasurePreserving (rightTranslate A.principal z) dq dq)
    [MeasurableSpace (LeftQuotient (kernel A.Z))] (dbar : Measure (LeftQuotient (kernel A.Z)))
    (hbar : IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar (borels hF).D.hG e) A.dz dbar)
    (hK : standardCompacts.K = A.D.K) (t : ℝ)

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "C₀" => component hF e hA hC frame A ha dq hr dbar hbar
local notation "h₀" => InductionData.hG (GLTwoBorels.D (borels hF))
local notation "dn" => ordinaryDatum.fibreHaar h₀ e
local notation "T" => AtZero.properTerm (DiscreteData.terms D₀) j₀
local notation "S" => DiscreteData.atRadius D₀ t
local notation "hp" => proper_finiteProfiles hF e hA hC frame A.D hK S j₀

theorem exchange_traceClass (B : TestCompacts ℚ GLTwo.G) (hB : standardCompacts.K = B.K)
    (s : Set (UnitaryClass.{0,0} (normOneSubgroup ℚ GLTwo.G))) (g : B.normOne) :
    IsTraceClass ((T).compression s dn g.val) := by
  let P : TraceFamily.{0,0,0} (normOneSubgroup ℚ GLTwo.G) :=
    { «ι» := Unit, term := fun _ => T, weight := fun _ => 1 }
  refine P.traceClass s dn g.val ?_ ()
  intro _
  exact SelectedTrace.hasTranslateEstimate_of_finite _ _ _ _
    (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
    ((T).finite_translateSpace h₀ s B (proper_finiteProfiles hF e hA hC frame B hB s j₀) g)

include ha hr hbar hK in
theorem exchange_integrable (g : A.D.normOne) :
    Integrable (fun q : LeftQuotient A.principal =>
      (T).trace S dn (CentralLift.translate q.out g.val) * (A.onKernel q.out : ℂ)) dq :=
  ((C₀).term_expansion t (some j₀) hp g).1

variable (L : A.Level)

/-- The entire proper contribution, including the Weyl and determinant factors. -/
def exchangeAt : L.space →ₗ[ℂ] ℂ :=
  (1 / 4 : ℂ) • (C₀).termAt t (some j₀) hp L

local notation "X" => exchangeAt hF e hA hC frame A ha dq hr dbar hbar hK t L

theorem exchangeAt_lift (f : L.space) (g : A.D.normOne)
    (hl : A.project g = extend L.V A.Z L.K A.ζ f.val) :
    X f = 1 / 4 * (T).projected S A.principal A.onKernel dn g.val dq :=
  congrArg ((1 / 4 : ℂ) * ·) ((C₀).termAt_lift t (some j₀) hp L f g hl)

/-- Use only the spherical part of the support of the exchange, on any lift. -/
theorem exchangeAt_expansion (f : L.space) (g : A.D.normOne)
    (hl : A.project g = extend L.V A.Z L.K A.ζ f.val) :
    HasSum (fun π : {π : (C₀).termSupport t (some j₀) // L.Unramified π.val} =>
      (1 / 4 * (T).coefficient π.val) * π.val.val.character dn g.val) (X f) := by
  refine (((C₀).termAt_spherical t (some j₀) hp L f).mul_left (1 / 4 : ℂ)).congr_fun fun π => ?_
  rw [mul_assoc, ((C₀).character_eq L f π.val π.val.property.2 g hl).1]
  rfl

theorem discreteAt_eq_main_add_exchange
    (hm : (mainTerm h₀).FiniteProfiles h₀ S A.D) (f : L.space) (g : A.D.normOne)
    (hl : A.project g = extend L.V A.Z L.K A.ζ f.val) :
    (C₀).discreteAt t L f =
      (mainTerm h₀).projected S A.principal A.onKernel dn g.val dq + X f := by
  rw [exchangeAt_lift hF e hA hC frame A ha dq hr dbar hbar hK t L f g hl]
  exact discreteAt_of_main hF e hA hC frame C₀ rfl hK t hm L f g hl

end Langlands.TraceFormula.Ordinary.MeasuredGLTwo
