import Langlands.Stabilization.StandardModel.SolvableAction
import Mathlib.Algebra.Lie.Killing

/-! The kernel of the Killing form on a reductive matrix group. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TangentKilling

open Endoscopy.Parameter Coefficient MatrixTangentLie LoweringMatrices LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {a : ComplexGL n}

def act (ha : Algebraic G) (hn : a ∈ Subgroup.normalizer (G : Set _)) :
    (lie ha) ≃ₗ⁅ℂ⁆ (lie ha) where
  toFun x := ⟨adj a x.val,adj_mem ha (fun u => (Subgroup.mem_normalizer_iff.mp hn u).mp) x.property⟩
  invFun x := ⟨adj a⁻¹ x.val,adj_mem ha (fun u =>
    (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hn) u).mp) x.property⟩
  left_inv x := Subtype.ext (by
    change adj a⁻¹ (adj a x.val) = x.val
    rw [← adj_mul,inv_mul_cancel,adj_one])
  right_inv x := Subtype.ext (by
    change adj a (adj a⁻¹ x.val) = x.val
    rw [← adj_mul,mul_inv_cancel,adj_one])
  map_add' x y := Subtype.ext (by
    change adj a (x.val + y.val) = adj a x.val + adj a y.val
    rw [adj,adj,adj,mul_add,add_mul])
  map_smul' c x := Subtype.ext (by
    change adj a (c • x.val) = c • adj a x.val
    rw [adj,adj,Matrix.mul_smul,Matrix.smul_mul])
  map_lie' {x y} := Subtype.ext (adj_lie a x.val y.val)

theorem invariant {L : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {x : L} (hx : x ∈ LieIdeal.killingCompl ℂ L ⊤) :
    e x ∈ LieIdeal.killingCompl ℂ L ⊤ := by
  apply (LieIdeal.mem_killingCompl _ _ _).mpr
  intro y _
  obtain ⟨z,rfl⟩ := e.surjective y
  change killingForm ℂ L (e z) (e x) = 0
  rw [killingForm_of_equiv_apply]
  exact (LieIdeal.mem_killingCompl _ _ _).mp hx z (LieSubmodule.mem_top _)

theorem central (hr : Reductive G) :
    LieIdeal.killingCompl ℂ (lie hr.1) ⊤ ≤ LieAlgebra.center ℂ (lie hr.1) := by
  let L := lie hr.1
  let I := LieIdeal.killingCompl ℂ L ⊤
  let _ : LieAlgebra.IsSolvable I := (LieIdeal.solvable_iff_le_radical ℂ L I).mpr
    (killingCompl_top_le_radical ℂ L)
  let D := SolvableAction.commutators I
  let _ : LieModule.IsNilpotent D (V n) := SolvableAction.nil I (V n)
  intro x hx
  apply (LieModule.mem_maxTrivSubmodule ℂ L L x).mpr
  intro y
  apply Subtype.ext
  change ⁅y.val,x.val⁆ = 0
  apply LoweringMatrices.zero (series (n := n) D) hr (L.lie_mem y.property x.property)
  intro a ha
  rw [adj_lie]
  let e := act hr.1 (Subgroup.le_normalizer ha)
  have h : ⁅e y,e x⁆ ∈ D :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (invariant e hx)
  exact lower_series D ⟨_,h⟩ (fun _ => rfl)

end Langlands.Stabilization.StandardModel.TangentKilling
