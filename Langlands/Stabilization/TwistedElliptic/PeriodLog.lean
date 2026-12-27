import Langlands.Stabilization.TwistedElliptic.PeriodSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Coordinates for logarithms on a finite free lattice -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.PeriodSpace

open Endoscopy.LocalDuality Multiplicative Filter
open scoped Topology

set_option autoImplicit false

variable (M : Type*) [AddCommGroup M] [Module.Free ℤ M]

/-- The normed space of logarithms in a chosen integral basis. -/
abbrev Coords := Module.Free.ChooseBasisIndex ℤ M → ℂ

/-- Extend prescribed basis values to an additive logarithm. -/
def linear : Coords M ≃ₗ[ℝ] Log M :=
  (Module.Free.chooseBasis ℤ M).constr ℝ

theorem linear_basis (v : Coords M) (i : Module.Free.ChooseBasisIndex ℤ M) :
    linear M v (Module.Free.chooseBasis ℤ M i) = v i :=
  Module.Basis.constr_basis _ _ _ _

theorem continuous_expUnit : Continuous fun z : ℂ => (expUnit z).toMul := by
  apply Units.continuous_iff.mpr
  have h : Continuous periodExp := by unfold periodExp; fun_prop
  refine ⟨h, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact h.inv₀ fun _ => Complex.exp_ne_zero _

theorem continuous_exponential [Module.Finite ℤ M] (m : M) :
    Continuous fun v : Coords M => (exponential M (linear M v) m).toMul := by
  let e : Coords M →ₗ[ℝ] ℂ :=
    (LinearMap.applyₗ' (R := ℤ) (S := ℝ) (M₂ := ℂ) m).comp (linear M).toLinearMap
  exact continuous_expUnit.comp e.continuous_of_finiteDimensional

/-- Periods in basis coordinates. -/
def periods : Module.Dual ℤ M →+ Coords M :=
  (linear M).symm.toAddEquiv.toAddMonoidHom.comp (integral M).toAddMonoidHom

theorem linear_periods (χ : Module.Dual ℤ M) : linear M (periods M χ) = integral M χ :=
  (linear M).apply_symm_apply _

theorem periods_injective : Function.Injective (periods M) :=
  (linear M).symm.injective.comp (integral_injective M)

theorem periods_discrete [Module.Finite ℤ M] : ∃ U : Set (Coords M), IsOpen U ∧ 0 ∈ U ∧
    ∀ v ∈ U, v ∈ (periods M).range → v = 0 := by
  refine ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, ?_⟩
  rintro v hv ⟨χ, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  funext i
  have h := (norm_le_pi_norm (periods M χ) i).trans_lt hv
  rw [← linear_basis M (periods M χ) i, linear_periods, integral_apply, Complex.norm_intCast, ← Int.cast_abs,
    ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h
  rw [← linear_basis M (periods M χ) i, linear_periods, integral_apply, h, Int.cast_zero]
  rfl

variable {M}

/-- The continuous difference operator for precomposition by a lattice automorphism. -/
def diff [Module.Finite ℤ M] (σ : M ≃ₗ[ℤ] M) : Coords M →L[ℝ] Coords M :=
  LinearMap.toContinuousLinearMap
    (((linear M).symm.toLinearMap.comp
      ((LinearMap.lcomp ℝ ℂ σ.toLinearMap).comp
        (linear M).toLinearMap)) - LinearMap.id)

theorem linear_diff [Module.Finite ℤ M] (σ : M ≃ₗ[ℤ] M) (v : Coords M) :
    linear M (diff σ v) = (linear M v).comp σ.toLinearMap - linear M v := by
  change linear M ((linear M).symm ((linear M v).comp σ.toLinearMap) - v) = _
  rw [map_sub, LinearEquiv.apply_symm_apply]

section Open

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Continuous basis coordinates separating points make the exponential open.
The principal logarithm gives a section continuous at the identity. -/
theorem open_of_coordinates (f : Multiplicative (Coords M) →* H)
    (c : H → Module.Free.ChooseBasisIndex ℤ M → ℂˣ)
    (hi : Function.Injective c) (hc : ∀ i, Continuous fun t => c t i)
    (he : ∀ v i, c (f (ofAdd v)) i = (expUnit (v i)).toMul) : IsOpenMap f := by
  have h1 (i) : (c 1 i : ℂ) = 1 := by
    rw [← map_one f, ← ofAdd_zero, he]
    simp
  let s : H → Multiplicative (Coords M) := fun t => ofAdd fun i =>
    Complex.log (c t i) / (2 * Real.pi * Complex.I)
  have hs : s 1 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change Complex.log (c 1 i) / _ = 0
    rw [h1, Complex.log_one, zero_div]
  have hcont : ContinuousAt s 1 := by
    change ContinuousAt (fun t i => Complex.log (c t i) / (2 * Real.pi * Complex.I)) 1
    refine continuousAt_pi.mpr fun i => ContinuousAt.div_const ?_ _
    exact (continuousAt_clog (by rw [h1]; exact Complex.one_mem_slitPlane)).comp
      (Units.continuous_val.comp (hc i)).continuousAt
  have hfs : Function.RightInverse s f := by
    intro t
    apply hi
    funext i
    rw [show s t = ofAdd (fun j => Complex.log (c t j) / (2 * Real.pi * Complex.I)) from rfl, he]
    apply Units.ext
    change periodExp _ = (c t i : ℂ)
    have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [periodExp, mul_div_cancel₀ _ hn, Complex.exp_log (Units.ne_zero _)]
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  have ht := hcont.tendsto
  rw [hs] at ht
  have hle := Filter.map_mono (m := f) ht
  rwa [Filter.map_map, hfs.comp_eq_id, Filter.map_id] at hle

end Open

end Langlands.Stabilization.TwistedElliptic.PeriodSpace
