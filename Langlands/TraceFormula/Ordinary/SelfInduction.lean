import Langlands.TraceFormula.Ordinary.InducingSections
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Self-induction and evaluation of sections at the identity -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.InducingSections

universe v w

variable {H : Type} [Group H] [TopologicalSpace H] {i : H →* H} {π : UnitaryClass.{0,w} H}
  (R : InducingSections.{v,w} i π)

/-- Norm formula when the quotient of the group by the inducing subgroup
is a single point with measure one. -/
def NormalizedAtOne : Prop := ∀ x : R.sections, ‖R.eval x 1‖ = ‖x.val‖

private theorem onto (e : R.E →ₗᵢ[ℂ] π.model.P.space)
    (he : ∀ g x, e (R.ρ g x) = π.model.act g (e x)) (hne : ∃ x : R.E, x ≠ 0) :
    Function.Surjective e := by
  let j := π.model.P.space.subtypeₗᵢ.comp e
  let W := j.toLinearMap.range
  have hW : W ≤ π.model.P.space := by
    rintro _ ⟨x,rfl⟩
    exact (e x).property
  have hc : IsClosed (W : Set π.model.E) := j.isometry.isClosedEmbedding.isClosed_range
  have hi (g : H) : ∀ y ∈ W, π.model.ρ g y ∈ W := by
    rintro _ ⟨x,rfl⟩
    exact ⟨R.ρ g x, congrArg Subtype.val (he g x)⟩
  have hn : W ≠ ⊥ := by
    obtain ⟨x,hx⟩ := hne
    intro hz
    have h : j x ∈ W := ⟨x,rfl⟩
    rw [hz, Submodule.mem_bot] at h
    exact hx (j.injective (h.trans (map_zero j).symm))
  have heq := (π.model.P.irreducible.2.2.2 W hW hc hi).resolve_left hn
  intro y
  obtain ⟨x,hx⟩ := (show y.val ∈ W from heq.symm ▸ y.property)
  exact ⟨x, Subtype.ext hx⟩

/-- Evaluation extends by density to an intertwining unitary. Surjectivity
uses irreducibility of the inducing representation. -/
theorem equivalence (hi : ∀ g, i g = g) (hn : R.NormalizedAtOne) (hne : ∃ x : R.E, x ≠ 0) :
    ∃ e : R.E ≃ₗᵢ[ℂ] π.model.P.space,
      (∀ x : R.sections, e x.val = R.eval x 1) ∧ ∀ g x, e (R.ρ g x) = π.model.act g (e x) := by
  let a : R.sections →ₗ[ℂ] π.model.P.space := (LinearMap.proj 1).comp R.eval
  have hd : DenseRange R.sections.subtype := R.dense.denseRange_val
  let _ : CompleteSpace π.model.P.space := π.model.P.irreducible.1.completeSpace_coe
  let e := a.extendOfIsometry hd hn
  have he (x : R.sections) : e x.val = R.eval x 1 := a.extendOfIsometry_eq hd hn x
  have hg (g : H) (x : R.E) : e (R.ρ g x) = π.model.act g (e x) := by
    let j : π.model.E →ₗᵢ[ℂ] π.model.E := { π.model.ρ g with norm_map' := π.model.isometry g }
    have heq : Set.EqOn (fun y => (e (R.ρ g y)).val) (fun y => j (e y).val)
        (R.sections : Set R.E) := by
      intro y hy
      let v : R.sections := ⟨y,hy⟩
      have hv := he ⟨R.ρ g v.val, R.stable g v⟩
      have hc := R.covariance g v 1
      rw [hi, mul_one] at hc
      rw [R.translate, one_mul, hc, ← he] at hv
      exact congrArg Subtype.val hv
    exact Subtype.ext (heq.closure
      (continuous_subtype_val.comp (e.continuous.comp (R.isometry g).continuous))
      (j.continuous.comp (continuous_subtype_val.comp e.continuous)) (R.dense x))
  exact ⟨LinearIsometryEquiv.ofSurjective e (R.onto e hg hne), he, hg⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (dg : Measure H) [IsFiniteMeasureOnCompacts dg] (f : C_c(H, ℂ))

/-- Equality of characters under the point norm normalization. -/
theorem character (hi : ∀ g, i g = g) (hn : R.NormalizedAtOne) (hne : ∃ x : R.E, x ≠ 0)
    (ht : IsTraceClass (R.action dg f)) :
    π.Traceable dg f ∧ π.character dg f = operatorTrace (R.action dg f) := by
  obtain ⟨e,_,he⟩ := R.equivalence hi hn hne
  have ha : π.model.integrated dg f = isometryConj e (R.action dg f) := by
    ext x : 1
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [isometryConj_apply, UnitaryModel.integrated_apply, R.action_apply]
    simpa only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, he] using
      e.toLinearIsometry.integral_comp_comm (μ := dg) (fun g => f g • R.ρ g y)
  change IsTraceClass (π.model.integrated dg f) ∧
    operatorTrace (π.model.integrated dg f) = operatorTrace (R.action dg f)
  rw [ha]
  exact ⟨isTraceClass_isometryConj e _ ht, operatorTrace_isometryConj e _ ht⟩

end Langlands.TraceFormula.Ordinary.InducingSections
