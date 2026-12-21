import Langlands.TraceFormula.Ordinary.GLTwoNormalized
import Langlands.TraceFormula.Ordinary.WeylFamily
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTermsProof

/-! # The ordinary GL₂ trace family with the standard operator at zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.Ordinary.GLTwo

variable {F : Type} [Field F] [NumberField F] {D : InductionData F (ambient F)}
  {C : StandardTermsGeometry D (MulEquiv.refl _) 1 1 (family F)} (R : AtZero C)

/-- The ordinary terms before the label supplies the selection. -/
def standardTerms : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F (ambient F)))
    (MulEquiv.refl _) 1 1 (AdelicGroupPoints.rationalSubgroup F (ambient F)) (family F)
    (fun l => (C.P l).Space) (fun i => (C.Q i).Space) := R.full Measure.haar

local notation "P₀" => standardTerms R

theorem exchange_standard :
    (C.Q (index F)).IsStandardAtZero (C.P ())
      ((P₀).intertwiningOp (index F)).toContinuousLinearEquiv.toContinuousLinearMap :=
  R.atZero (index F)

theorem exchange_transfer :
    ∃ hT : ∀ x ∈ (R.source ()).R.forms,
        (P₀).transferOp (index F) x ∈ (R.target (index F)).R.forms,
      ∀ (x : (R.source ()).R.forms) (g : AdelicGroupPoints F (ambient F)),
        ((R.target (index F)).R.eval ⟨(P₀).transferOp (index F) x, hT x x.2⟩).val g =
          ((R.source ()).R.eval x).val ((exchange F)⁻¹ * g) :=
  transfer_on_forms F P₀

variable (C)

/-- A realization using the standard return operator at zero. -/
def realization : AtZero C := AtZero.ofGeometry C realizedStandardTerms

local notation "N" => normOneSubgroup F (ambient F)

/-- The ordinary trace family for the diagonal Levi and the ambient group. -/
def ordinaryFamily : TraceFamily.{0,0,0} N := (realization C).family (reductive F)

theorem ordinaryFamily_coefficient (π : UnitaryClass.{0,0} N) :
    (ordinaryFamily C).coefficient π = (mainTerm (reductive F)).coefficient π +
      1 / 4 * ((realization C).properTerm (index F)).coefficient π :=
  ((realization C).coefficient (reductive F) π).trans
    (congrArg ((mainTerm (reductive F)).coefficient π + ·)
      (sum_index F fun i => ((realization C).properTerm i).coefficient π))

theorem ordinaryFamily_trace (s : Set (UnitaryClass.{0,0} N))
    (dg : Measure N) [IsFiniteMeasureOnCompacts dg] (k : C_c(N, ℂ)) :
    (ordinaryFamily C).trace s dg k = (mainTerm (reductive F)).trace s dg k +
      1 / 4 * ((realization C).properTerm (index F)).trace s dg k :=
  ((realization C).trace (reductive F) s dg k).trans
    (congrArg ((mainTerm (reductive F)).trace s dg k + ·)
      (sum_index F fun i => ((realization C).properTerm i).trace s dg k))

end Langlands.TraceFormula.Ordinary.GLTwo
