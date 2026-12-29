import Langlands.TraceFormula.Ordinary.OutsideSplitRadius
import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization
import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # The split torus Hecke transform as a twisted representation trace -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

section Scalar
universe u v
variable {H : Type u} [Group H] [TopologicalSpace H]
  (M : UnitaryModel.{u,v} H) (c : H → ℂ)
  (h : ∀ g (x : M.P.space), M.act g x = c g • x)

include h in
theorem scalar_finrank : Module.finrank ℂ M.P.space = 1 := by
  let v := M.P.point.val
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 from M.P.norm_point.trans_ne one_ne_zero)
  let W := Submodule.span ℂ {v}
  have hw : W ≤ M.P.space := (Submodule.span_singleton_le_iff_mem ..).mpr M.P.point.property
  have ht : W = M.P.space := by
    apply Or.resolve_left (M.P.irreducible.2.2.2 W hw W.closed_of_finiteDimensional ?_)
    · exact Submodule.span_singleton_eq_bot.not.mpr hv
    intro g x hx
    have he : M.ρ g x = c g • x := congrArg Subtype.val (h g ⟨x, hw hx⟩)
    rw [he]
    exact W.smul_mem _ hx
  rw [← ht]
  exact finrank_span_singleton hv

include h in
theorem scalar_trace [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (dg : Measure H) [IsFiniteMeasureOnCompacts dg] (f : C_c(H, ℂ)) :
    (UnitaryClass.ofModel M).Traceable dg f ∧
    (UnitaryClass.ofModel M).character dg f = ∫ g, f g * c g ∂dg := by
  have hd := scalar_finrank M c h
  let : FiniteDimensional ℂ M.P.space := Module.finite_of_finrank_pos (hd ▸ Nat.zero_lt_one)
  have he : M.integrated dg f = (∫ g, f g * c g ∂dg) • ContinuousLinearMap.id ℂ M.P.space := by
    ext x
    rw [UnitaryModel.integrated_apply]
    simp_rw [h, smul_smul]
    rw [integral_smul_const]
    rfl
  obtain ⟨ht, hc⟩ := UnitaryClass.character_ofModel M dg f (isTraceClass_of_finiteDimensional _)
  refine ⟨ht, hc.trans ?_⟩
  rw [he, operatorTrace_smul _ _ (isTraceClass_of_finiteDimensional _),
    IsotypicTrace.operatorTrace_eq_linearMap_trace, ContinuousLinearMap.coe_id, LinearMap.trace_id, hd,
    Nat.cast_one, mul_one]

end Scalar

namespace SplitDual
variable (K : Type) [Field K] [NumberField K]
local notation "A" => AdelicGroupPoints K (group K)

/-- The twist by the unitary norm power on the adelic torus. -/
def normPhase (t : ℝ) : A →ₜ* Circle where
  toFun g := ⟨onAdeles (HeckeCharacter.unitaryNormPower K t) g,
    mem_sphere_zero_iff_norm.mpr (norm_onAdeles _ (HeckeCharacter.unitaryNormPower_isUnitary K t) g)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)
  continuous_toFun := (continuous_onAdeles _).subtype_mk _

variable {K}
variable (π : UnitaryClass.{0,0} (normOneSubgroup K (group K)))

private theorem twisted_continuous (t : ℝ) (x : π.model.E) :
    Continuous (fun g : A => (normPhase K t g : ℂ) •
      π.model.inflated (reductive K) g x) := by
  have hc : Continuous (fun g : A => canonicalNormOneProjection (reductive K) g) :=
    (intrinsicNormOneDecomposition K (group K) (reductive K)).symm.continuous.snd
  have hφ : Continuous (fun g : A => (normPhase K t g : ℂ)) :=
    continuous_subtype_val.comp (normPhase K t).continuous
  exact hφ.smul ((π.model.continuous x).comp hc)

/-- Inflate the actual norm-one model and then twist by the real parameter. -/
def twistedModel (t : ℝ) : UnitaryModel.{0,0} A where
  E := π.model.E
  ρ := characterTwist (π.model.inflated (reductive K)) (normPhase K t).toMonoidHom
  isometry := norm_characterTwist (π.model.inflated_norm (reductive K)) _
  continuous := twisted_continuous π t
  P :=
    { space := π.model.P.space
      irreducible := (isIrreducibleSubrepresentation_characterTwist_iff _ _ _).mpr
        (π.model.inflated_irreducible (reductive K))
      point := π.model.P.point
      norm_point := π.model.P.norm_point }

variable (hπ : π ∈ Set.range (mainTerm (reductive K)).classOf)

theorem twistedModel_act (t : ℝ) (g : A) (x : (twistedModel π t).P.space) :
    (twistedModel π t).act g x = onAdeles (twist (discreteCharacter π hπ) t) g • x := by
  apply Subtype.ext
  change (normPhase K t g : ℂ) • π.model.inflated (reductive K) g x.val = _
  rw [discreteCharacter_action π hπ g x, smul_smul, mul_comm]
  rfl

theorem twistedModel_trace (t : ℝ) (f : C_c(A, ℂ)) :
    (UnitaryClass.ofModel (twistedModel π t)).Traceable Measure.haar f ∧
    (UnitaryClass.ofModel (twistedModel π t)).character Measure.haar f =
      testTransform (discreteCharacter π hπ) f t :=
  scalar_trace (twistedModel π t) _ (twistedModel_act π hπ t) Measure.haar f

end SplitDual
end Langlands.TraceFormula.Ordinary.OutsideRatios
