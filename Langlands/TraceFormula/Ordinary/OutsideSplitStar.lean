import Langlands.TraceFormula.Ordinary.OutsideSplitChamber

/-! # Change of reference chamber for a unitary character of the split torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Langlands.GMFamily
open scoped ComplexConjugate
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Stabilization.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Stabilization.Local.WeightedCharacters
open Langlands.LocalFactor Langlands.LocalFactor.PadicAbelian

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

theorem star_torus (t : ℂˣ) : star (torus t) = torus (star t) := by
  apply Units.ext
  rw [Units.coe_star, torus_val, torus_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, torusMatrix]

theorem star_upper (a : ℂ) : star (upper a) = lower (conj a) := by
  apply Units.ext
  rw [Units.coe_star]
  change star (upperMatrix a) = lowerMatrix (conj a)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, upperMatrix, lowerMatrix]

theorem star_lower (a : ℂ) : star (lower a) = upper (conj a) := by
  rw [← star_star (upper (conj a)), star_upper, starRingEnd_self_apply]

theorem star_dual {g : ComplexGL 3} (hg : g ∈ dualGroup) : star g ∈ dualGroup := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [star_upper]
      exact lower_mem _
    · rw [star_lower]
      exact upper_mem _
  | one => rw [star_one]; exact dualGroup.one_mem
  | mul x y _ _ hx hy => rw [star_mul]; exact dualGroup.mul_mem hy hx
  | inv x _ hx => rw [star_inv]; exact dualGroup.inv_mem hx

theorem positive_star : Adjoint.StarCompatible positive := by
  refine ⟨fun _ hg => star_dual hg, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := fixed.surjective z
  refine ⟨fixed (star t⁻¹), ?_, ?_⟩
  · rw [fixed_val, fixed_val, star_torus, star_star, map_inv, inv_inv]
  · rw [positive_fixed, positive_fixed, Units.coe_star]
    exact star_star _

theorem unitary_torus {t : ℂˣ} (ht : ‖(t : ℂ)‖ = 1) :
    Adjoint.UnitaryClass splitLevi (torus t) := by
  have he : star t = t⁻¹ := by
    apply Units.ext
    rw [Units.coe_star, Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj ht).symm
  refine ⟨1, ?_⟩
  change 1 * (star (torus t))⁻¹ = torus t * 1
  rw [one_mul, mul_one, star_torus, he, map_inv, inv_inv]

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V T : Finset (FinitePlace K)} (h : ramified χ ⊆ V)

theorem unitary (hu : χ.IsUnitary) : Satake.Unitary (family χ V h) := by
  intro v hv
  let t := χ.finiteComponent v (uniformizerUnit (topologicalData v))
  exact ⟨lift t, rfl, unitary_torus (t := t) (hu _)⟩

theorem compatible : Satake.StarCompatible (upperWeight K) (family χ V h) :=
  fun _ _ _ => positive_star

variable {P : Finset ℝ} (hP : P ∈ parabolics roots axis)

/-- Outside coefficient computed with any chamber as reference. -/
def oriented (h : ramified χ ⊆ V) (hu : χ.IsUnitary) (hP : P ∈ parabolics roots axis) :
    Coefficients axis :=
  Satake.r roots axis (Satake.reorient root_set upper_chamber hP (upperWeight K))
    (family χ V h) ((order χ h).reorient root_set upper_chamber hP
      (compatible χ h) (unitary χ h hu))

variable {L : Submodule ℝ ℝ}
include hP

theorem coefficient_eq_oriented (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) :
    coefficient χ h L = oriented χ h hu hP L :=
  Satake.r_reorient root_set axis_levi upper_chamber hP (order χ h)
    (compatible χ h) (unitary χ h hu) hL _

theorem change_oriented (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) (i : V ⊆ T) :
    coefficient χ h L = combine roots axis (oriented χ (h.trans i) hu hP)
      (finiteCoefficient (T \ V) (Satake.blocks
        (Satake.reorient root_set upper_chamber hP (upperWeight K)) (family χ V h))
        roots axis P) L :=
  Satake.change_reorient root_set axis_levi upper_chamber hP (order χ h)
    (compatible χ h) (unitary χ h hu) hL i

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
