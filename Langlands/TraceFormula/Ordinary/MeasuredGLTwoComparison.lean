import Langlands.TraceFormula.Ordinary.FiniteTermLabels
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoExchange
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoFrequency

/-! # Normalized radius comparison for the ordinary GL₂ exchange -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported FourierTransform SchwartzMap
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

namespace MeasuredGLTwo

open CentralFibre

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (L : AdelicLevels ℚ GLTwo.G) (V : Finset (Langlands.Global.FinitePlace ℚ))
    (b : HeightProfile (EuclideanSpace ℝ (Fin n))) (t : ℝ)

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "h₀" => InductionData.hG (GLTwoBorels.D (borels hF))
local notation "dn" => ordinaryDatum.fibreHaar h₀ e
local notation "T" => AtZero.properTerm (DiscreteData.terms D₀) j₀
local notation "N" => normOneSubgroup ℚ GLTwo.G

/-- The proper contribution to the normalized radius sum at height zero.
Each label is evaluated by integrating the actual proper frequency trace. -/
def normalizedExchangeRadius (k : C_c(N, ℂ)) : ℂ :=
  ∑' a : (D₀).LabelFibre L V t, ∫ p, (D₀).terms.properFrequency L.L V a.val e b k p

theorem integral_exchange_label (k : C_c(N, ℂ)) (a : (D₀).LabelFibre L V t)
    (ht : IsTraceClass ((T).compression ((D₀).labelled L V a.val) dn k)) :
    Integrable ((D₀).terms.properFrequency L.L V a.val e b k) ∧
    (∫ p, (D₀).terms.properFrequency L.L V a.val e b k p) =
      1 / 4 * (T).trace ((D₀).labelled L V a.val) dn k := by
  have eq : (D₀).terms.properFrequency L.L V a.val e b k =
      fun p => 1 / 4 * (𝓕 b.val p * (T).trace ((D₀).labelled L V a.val) dn k) := by
    funext p
    unfold AtZero.properFrequency
    rw [proper_sum hF e hA hC frame]
    exact congrArg ((1 / 4 : ℂ) * ·)
      ((D₀).terms.heightProper_of_traceClass L.L V a.val e b k j₀ ht p).2
  rw [eq]
  exact ⟨((𝓕 b.val).integrable.mul_const _).const_mul _,
    by rw [integral_const_mul, integral_mul_const, b.integral_fourier, one_mul]⟩

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable (A : CentralDatum ℚ GLTwo.G) (ha : ∀ z : A.principal, A.onKernel z.val = 1)
    [MeasurableSpace (LeftQuotient A.principal)] [BorelSpace (LeftQuotient A.principal)]
    (dq : Measure (LeftQuotient A.principal)) [IsProbabilityMeasure dq]
    (hr : ∀ z, MeasurePreserving (rightTranslate A.principal z) dq dq)
    [MeasurableSpace (LeftQuotient (kernel A.Z))] (dbar : Measure (LeftQuotient (kernel A.Z)))
    (hbar : IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar (borels hF).D.hG e) A.dz dbar)
    (hK : standardCompacts.K = A.D.K) (g : A.D.normOne)

local notation "C₀" => component hF e hA hC frame A ha dq hr dbar hbar
local notation "hp" => proper_finiteProfiles hF e hA hC frame A.D hK (DiscreteData.atRadius D₀ t) j₀
local notation "R₀" => normalizedExchangeRadius hF e hA hC frame L V b t

include ha hr hbar hK in
/-- The central translate is taken before the label selection and frequency integral. -/
theorem translated_exchange_label (z : kernel A.Z) (a : (D₀).LabelFibre L V t) :
    Integrable ((D₀).terms.properFrequency L.L V a.val e b (CentralLift.translate z g.val)) ∧
    (∫ p, (D₀).terms.properFrequency L.L V a.val e b (CentralLift.translate z g.val) p) =
      1 / 4 * (T).trace ((D₀).labelled L V a.val) dn (CentralLift.translate z g.val) :=
  integral_exchange_label hF e hA hC frame L V b t _ a
    ((C₀).translated_term_traceClass L V t (some j₀) hp g z a)

include hK in
theorem normalizedExchangeRadius_hasSum (z : kernel A.Z) :
    HasSum (fun a : (D₀).LabelFibre L V t =>
      ∫ p, (D₀).terms.properFrequency L.L V a.val e b (CentralLift.translate z g.val) p)
      (1 / 4 * (C₀).termLabels L V t (some j₀) (CentralLift.translate z g.val)) := by
  refine (((C₀).translated_term_hasSum L V t (some j₀) hp g z).mul_left
    (1 / 4 : ℂ)).congr_fun fun a => ?_
  exact (translated_exchange_label hF e hA hC frame L V b t A ha dq hr dbar hbar hK g z a).2

/-- At the fibre Haar measure the projected proper radius sum is the exchange
distribution, with the factor one quarter already included. -/
theorem normalizedExchangeRadius_average (B : A.Level) (h : B.MatchesOutside L V)
    (hc : OutsideAlgebra.SphericalOff L V) (f : B.space)
    (hl : A.project g = extend B.V A.Z B.K A.ζ f.val) :
    Integrable (fun q : LeftQuotient A.principal =>
      R₀ (CentralLift.translate q.out g.val) * (A.onKernel q.out : ℂ)) dq ∧
    CentralProjection.average A.principal dq A.onKernel
      (fun z => R₀ (CentralLift.translate z g.val)) =
      exchangeAt hF e hA hC frame A ha dq hr dbar hbar hK t B f := by
  have hg := B.leftInvariantProjection_of_project_eq g.val f (hl.trans (B.adelic_apply f).symm)
  have hav := (C₀).termLabels_average L V t (some j₀) hp g B h hc hg
  have eq (z : kernel A.Z) : R₀ (CentralLift.translate z g.val) =
      1 / 4 * (C₀).termLabels L V t (some j₀) (CentralLift.translate z g.val) :=
    (normalizedExchangeRadius_hasSum hF e hA hC frame L V b t A ha dq hr dbar hbar hK g z).tsum_eq
  rw [exchangeAt_lift hF e hA hC frame A ha dq hr dbar hbar hK t B f g hl]
  unfold CentralProjection.average
  simp only [eq, mul_assoc]
  refine ⟨hav.1.const_mul (1 / 4 : ℂ), ?_⟩
  rw [integral_const_mul]
  exact congrArg ((1 / 4 : ℂ) * ·) hav.2

end MeasuredGLTwo
end Langlands.TraceFormula.Ordinary
