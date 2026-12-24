import Langlands.TraceFormula.Ordinary.ChamberDescent
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Weighted operators of induced chamber families -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Langlands.GMFamily Filter Classical InnerProductSpace
open scoped InnerProductSpace Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise convergence of all matrix coefficients along a countably generated
filter on a Hilbert space gives a bounded operator. -/
theorem exists_operator_of_weak_limit [CompleteSpace H] {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] (T : ι → H →L[ℂ] H) {f : H → H → ℂ}
    (h : ∀ z y, Tendsto (fun i => ⟪z, T i y⟫_ℂ) l (𝓝 (f z y))) :
    ∃ A : H →L[ℂ] H, ∀ z y, ⟪z, A y⟫_ℂ = f z y := by
  let g (z : H) : H →L[ℂ] ℂ := continuousLinearMapOfTendsto
    (fun i => (innerSL ℂ z).comp (T i)) (f := f z) (tendsto_pi_nhds.mpr (h z))
  have hg (z y : H) : g z y = f z y := rfl
  have hc (z y : H) : Tendsto (fun i => ⟪T i y, z⟫_ℂ) l (𝓝 (conj (f z y))) := by
    simpa only [Function.comp_def, inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp (h z y)
  let k (y : H) : StrongDual ℂ H := continuousLinearMapOfTendsto
    (fun i => innerSL ℂ (T i y)) (f := fun z => conj (f z y))
    (tendsto_pi_nhds.mpr fun z => hc z y)
  let A (y : H) := (toDual ℂ H).symm (k y)
  have he (z y : H) : ⟪z, A y⟫_ℂ = g z y := by
    rw [← inner_conj_symm, show ⟪A y, z⟫_ℂ = k y z from toDual_symm_apply]
    exact starRingEnd_self_apply (f z y)
  let B : H →ₗ[ℂ] H :=
    { toFun := A
      map_add' := by
        intro x y
        apply ext_inner_left ℂ
        intro z
        rw [he, inner_add_right, he, he, map_add]
      map_smul' := by
        intro c y
        apply ext_inner_left ℂ
        intro z
        rw [he, inner_smul_right, he, map_smul, smul_eq_mul, RingHom.id_apply] }
  have hb : Continuous B := by
    apply B.continuous_of_seq_closed_graph
    intro u x y hu hv
    apply ext_inner_left ℂ
    intro z
    change ⟪z, y⟫_ℂ = ⟪z, A x⟫_ℂ
    rw [he]
    apply tendsto_nhds_unique (((innerSL ℂ z).continuous.tendsto y).comp hv)
    exact (((g z).continuous.tendsto x).comp hu).congr
      (fun n => (he z (u n)).symm)
  exact ⟨⟨B, hb⟩, fun z y => (he z y).trans (hg z y)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a U : Submodule ℝ E}

/-- Operator functions indexed by chambers on the imaginary parameter space. -/
abbrev Operators (a : Submodule ℝ E) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Finset E → StrongDual ℝ a → H →L[ℂ] H

namespace Operators

variable (T : Operators a H)

def matrix (z y : H) : Family a := fun Q Λ => ⟪z, T Q Λ y⟫_ℂ

/-- The finite weighted sum on `U` before taking the limit at zero. -/
def sum (R : Finset E) (U : Submodule ℝ E) (Λ : StrongDual ℝ U) : H →L[ℂ] H :=
  ∑ Q ∈ parabolics R U, (theta U Q Λ)⁻¹ •
    if h : ∃ Q' ∈ parabolics R a, Q ⊆ Q' then T h.choose (extendParam U a Λ) else 0

theorem inner_sum_eq (R : Finset E) (U : Submodule ℝ E) (Λ : StrongDual ℝ U) (z y : H) :
    ⟪z, T.sum R U Λ y⟫_ℂ = cM R U (inducedFamily R U a (T.matrix z y)) Λ := by
  rw [sum, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [smul_apply, inner_smul_right, mul_comm]
  unfold inducedFamily
  split <;> simp [matrix]

variable [CompleteSpace H]

theorem exists_induced (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hT : ∀ z y, IsFamily R a (T.matrix z y)) (hU : U ∈ leviSpaces R a) :
    ∃ A : H →L[ℂ] H, ∀ z y, ⟪z, A y⟫_ℂ = inducedValue R a (T.matrix z y) U := by
  have : (approach R U).IsCountablyGenerated := by unfold approach; infer_instance
  apply exists_operator_of_weak_limit (l := approach R U)
    (fun x => T.sum R U (innerSL ℝ x))
  intro z y
  simp only [inner_sum_eq]
  exact induced_limit hR ha (hT z y) hU

/-- The weighted induced operator, extended by zero if its weak values
are not represented by a bounded operator. -/
def induced (R : Finset E) (U : Submodule ℝ E) : H →L[ℂ] H :=
  if h : ∃ A : H →L[ℂ] H, ∀ z y, ⟪z, A y⟫_ℂ = inducedValue R a (T.matrix z y) U then
    h.choose else 0

theorem inner_induced (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hT : ∀ z y, IsFamily R a (T.matrix z y)) (hU : U ∈ leviSpaces R a) (z y : H) :
    ⟪z, T.induced R U y⟫_ℂ = inducedValue R a (T.matrix z y) U := by
  have h := T.exists_induced hR ha hT hU
  rw [induced, dite_eq_left h]
  exact h.choose_spec z y

end Operators
end Langlands.TraceFormula.Ordinary.ChamberSplitting
