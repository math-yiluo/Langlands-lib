import Langlands.TraceFormula.Ordinary.RationalGLTwo
import Langlands.TraceFormula.Ordinary.CentralQuotientMeasures
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoFubini
import Langlands.TraceFormula.Ordinary.NormalizedRadius

/-! # Central projection of the rational GL₂ exchange at a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.RationalGLTwo

open CentralFibre TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable {n : ℕ} (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (frame : ArchCartanFrame ℚ GLTwo.G pair.D.hsmooth)
    (A : CentralDatum ℚ GLTwo.G) (t : ℝ) (B : A.Level)

local notation "N" => normOneSubgroup ℚ GLTwo.G
local notation "T" => exchange e frame
local notation "S" => DiscreteData.atRadius (data e frame) t
local notation "dn" => ordinaryDatum.fibreHaar pair.D.hG e

/-- Classes at this radius with the prescribed central character, a vector
fixed by the outside level and nonzero difference of coefficients. -/
def support : Set (UnitaryClass.{0,0} N) :=
  {π | π ∈ S ∧ π.HasCharacter A.onKernel ∧ B.Unramified π ∧ correction e frame π ≠ 0}

variable [A.dz.IsHaarMeasure] [MeasurableSpace (LeftQuotient A.principal)]
    [BorelSpace (LeftQuotient A.principal)] [CompactSpace (LeftQuotient A.principal)]
    [MeasurableSpace (LeftQuotient (kernel A.Z))] [BorelSpace (LeftQuotient (kernel A.Z))]
    (ha : ∀ z : A.principal, A.onKernel z.val = 1) (hK : MeasuredGLTwo.standardCompacts.K = A.D.K)

local notation "dq" => CentralDatum.principalProbability A
local notation "hr" => CentralDatum.principalProbability_right A
local notation "dbar" => CentralDatum.ambientQuotient A pair.D.hG e
local notation "hbar" => CentralDatum.ambientQuotient_compatible A pair.D.hG e

/-- Use the quotient by counting measure, normalized to have mass one, and
the quotient of the height-fibre Haar by the given central Haar measure. -/
def component : DiscreteComponent.{0} ℚ GLTwo.G :=
  MeasuredGLTwo.component glTwoFamily e leviHeightAction glTwoCoefficient frame
    A ha dq hr dbar hbar

local notation "C₀" => component e frame A ha

/-- The linear proper contribution at radius `t`, including its weight. -/
def properAt : B.space →ₗ[ℂ] ℂ :=
  MeasuredGLTwo.exchangeAt glTwoFamily e leviHeightAction glTwoCoefficient frame
    A ha dq hr dbar hbar hK t B

local notation "Y" => properAt e frame A t B ha hK

variable (f : B.space) (g : A.D.normOne)
    (hl : A.project g = extend B.V A.Z B.K A.ζ f.val)

include hl in
theorem properAt_lift :
    Y f = 1 / 4 * (T).projected S A.principal A.onKernel dn g.val dq :=
  MeasuredGLTwo.exchangeAt_lift glTwoFamily e leviHeightAction glTwoCoefficient frame
    A ha dq hr dbar hbar hK t B f g hl

include hl in
theorem properAt_expansion :
    (∀ π : support e frame A t B, π.val.Traceable dn g.val) ∧
    HasSum (fun π : support e frame A t B => correction e frame π * π.val.character dn g.val)
      (Y f) := by
  refine ⟨fun π => (expansion e frame A.D hK S g).1 ⟨π, π.property.1⟩ π.property.2.2.2, ?_⟩
  let R := {π : (C₀).termSupport t (some (index e frame)) // B.Unramified π.val}
  let j : R → support e frame A t B := fun π =>
    ⟨π.val, π.val.property.1.1, π.val.property.2, π.property,
      (correction_ne_zero e frame π.val).mpr π.val.property.1.2⟩
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun π : support e frame A t B => π.val) h))
  have hj : Function.Surjective j := fun π =>
    ⟨⟨⟨π.val, ⟨π.property.1, (correction_ne_zero e frame π).mp π.property.2.2.2⟩,
      π.property.2.1⟩, π.property.2.2.1⟩, rfl⟩
  refine (hi.hasSum_iff (f := fun π : support e frame A t B =>
    correction e frame π * π.val.character dn g.val) (fun π h => (h (hj π)).elim)).mp ?_
  refine (MeasuredGLTwo.exchangeAt_expansion glTwoFamily e leviHeightAction glTwoCoefficient frame
    A ha dq hr dbar hbar hK t B f g hl).congr_fun fun π => ?_
  change correction e frame (j π) * _ = _
  rw [correction_eq]
  rfl

variable (L : AdelicLevels ℚ GLTwo.G) (V : Finset (Langlands.Global.FinitePlace ℚ))
    (b : HeightProfile (EuclideanSpace ℝ (Fin n))) (h : B.MatchesOutside L V)
    (hc : OutsideAlgebra.SphericalOff L V)

local notation "R₀" => MeasuredGLTwo.normalizedExchangeRadius glTwoFamily e
  leviHeightAction glTwoCoefficient frame L V b t
local notation "U" => MeasuredGLTwo.exchangeIntegrand glTwoFamily e
  leviHeightAction glTwoCoefficient frame L V b t A g

include hl h hc

/-- The two orders of the proper comparison, on every lift and for every
height profile. The product integrates with respect to the probability
on the principal quotient and Euclidean frequency volume. -/
theorem properAt_normalized :
    Integrable (fun q : LeftQuotient A.principal =>
      R₀ (CentralLift.translate q.out g.val) * (A.onKernel q.out : ℂ)) dq ∧
    CentralProjection.average A.principal dq A.onKernel
      (fun z => R₀ (CentralLift.translate z g.val)) = Y f ∧
    (∀ a, Integrable (U a) ((dq).prod volume)) ∧
    Summable (fun a => ∫ x, ‖U a x‖ ∂(dq).prod volume) ∧
    Integrable (fun x => ∑' a, U a x) ((dq).prod volume) ∧
    (∫ x, ∑' a, U a x ∂(dq).prod volume) = Y f ∧
    HasSum (fun a => ∫ x, U a x ∂(dq).prod volume) (Y f) := by
  obtain ⟨hi, he⟩ := MeasuredGLTwo.normalizedExchangeRadius_average glTwoFamily e
    leviHeightAction glTwoCoefficient frame L V b t A ha dq hr dbar hbar hK g B h hc f hl
  obtain ⟨hu, hs, ht, hv⟩ := MeasuredGLTwo.exchangeIntegrand_absolute glTwoFamily e
    leviHeightAction glTwoCoefficient frame L V b t A ha dq hr dbar hbar hK g
  have hw := MeasuredGLTwo.exchangeIntegrand_hasSum glTwoFamily e
    leviHeightAction glTwoCoefficient frame L V b t A ha dq hr dbar hbar hK g B h hc f hl
  exact ⟨hi, he, hu, hs, ht, hv.unique hw, hw⟩

/-- With finite profiles for the main term, the normalized full sum and
the ordinary distribution agree, and subtracting the main trace gives
the independently defined linear proper contribution. -/
theorem normalizedAverage_sub_main
    (hm : (mainTerm pair.D.hG).FiniteProfiles pair.D.hG S A.D) :
    (C₀).normalizedAverage L V e b t g = (C₀).discreteAt t B f ∧
    (C₀).normalizedAverage L V e b t g -
      (mainTerm pair.D.hG).projected S A.principal A.onKernel dn g.val dq = Y f := by
  have he := (C₀).estimated_of_finiteProfiles t
    (MeasuredGLTwo.finiteProfiles_of_main glTwoFamily e leviHeightAction glTwoCoefficient
      frame C₀ rfl hK t hm)
  have hh := (C₀).normalizedAverage_lift L V e b t g B h hc f (he _) (he g) hl
  have hd : (C₀).fibreFactor e = 1 := Measure.haarScalarFactor_self dn
  rw [hd, NNReal.coe_one, Complex.ofReal_one, one_mul] at hh
  refine ⟨hh, sub_eq_iff_eq_add'.mpr (hh.trans ?_)⟩
  exact MeasuredGLTwo.discreteAt_eq_main_add_exchange glTwoFamily e leviHeightAction
    glTwoCoefficient frame A ha dq hr dbar hbar hK t B hm f g hl

end Langlands.TraceFormula.Ordinary.RationalGLTwo
