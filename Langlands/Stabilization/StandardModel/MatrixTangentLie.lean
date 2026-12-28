import Langlands.Stabilization.StandardModel.TangentExp
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Subalgebra

/-! # The matrix Lie algebra of an algebraic group -/

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology
namespace Langlands.Stabilization.StandardModel.MatrixTangentLie

open Endoscopy.Parameter TangentExp NormedSpace Filter
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {X Y : Mat n}

def adj (a : ComplexGL n) (X : Mat n) := a.val * X * a⁻¹.val

theorem adj_mul (a b : ComplexGL n) (X : Mat n) : adj (a*b) X = adj a (adj b X) := by
  simp only [adj, mul_inv_rev, Units.val_mul, mul_assoc]

theorem adj_one (X : Mat n) : adj (1 : ComplexGL n) X = X := by simp [adj]

theorem adj_product (a : ComplexGL n) (X Y : Mat n) :
    adj a (X*Y) = adj a X * adj a Y := by
  simp only [adj, mul_assoc, ← mul_assoc a⁻¹.val a.val, Units.inv_mul, one_mul]

theorem adj_lie (a : ComplexGL n) (X Y : Mat n) :
    adj a ⁅X,Y⁆ = ⁅adj a X, adj a Y⁆ := by
  change adj a (X*Y-Y*X) = adj a X * adj a Y - adj a Y * adj a X
  rw [← adj_product, ← adj_product]
  simp only [adj,mul_sub,sub_mul]

theorem adj_curve (a : ComplexGL n) (V : Mat n) (t : ℂ) :
    curve (adj a V) t = a * curve V t * a⁻¹ := by
  apply Units.ext
  simp only [curve_val, Units.val_mul, adj]
  rw [← smul_mul_assoc, ← mul_smul_comm]
  exact exp_units_conj a (t • V)

theorem adj_mem (ha : Algebraic G) {a : ComplexGL n}
    (hn : ∀ u ∈ G, a*u*a⁻¹ ∈ G) (hx : Tangent G X) : Tangent G (adj a X) := by
  rw [tangent_iff ha]
  intro z
  rw [adj_curve]
  exact hn _ (curve_mem ha hx z)

theorem adj_self (ha : Algebraic G) {a : ComplexGL n}
    (h : a ∈ G) (hx : Tangent G X) : Tangent G (adj a X) :=
  adj_mem ha (fun _ hu => G.mul_mem (G.mul_mem h hu) (G.inv_mem h)) hx

def space (ha : Algebraic G) : Submodule ℂ (Mat n) where
  carrier := {X | Tangent G X}
  zero_mem' := (tangent_iff ha).mpr fun t => by
    rw [show curve (0 : Mat n) t = 1 from Units.ext (by simp)]
    exact G.one_mem
  add_mem' := by
    intro X Y hx hy
    let f (t : ℂ) : G := ⟨curve X t * curve Y t, G.mul_mem (curve_mem ha hx t) (curve_mem ha hy t)⟩
    apply tangent_of_deriv (f := f) (Subtype.ext (by simp [f]))
    have h := (curve_deriv X).mul (curve_deriv Y)
    simpa only [curve_zero, Units.val_one, mul_one, one_mul] using! h
  smul_mem' := by
    intro c X hx
    apply (tangent_iff ha).mpr
    intro t
    rw [show curve (c • X) t = curve X (t*c) from Units.ext (by simp [mul_smul])]
    exact curve_mem ha hx _

theorem deriv_mem (S : Submodule ℂ (Mat n)) {f : ℂ → Mat n} (hf : ∀ z, f z ∈ S)
    (hd : HasDerivAt f X 0) : X ∈ S := by
  apply S.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero
  exact Eventually.of_forall fun z => S.smul_mem _ (S.sub_mem (hf _) (hf _))

theorem adj_deriv (X Y : Mat n) :
    HasDerivAt (fun z : ℂ => adj (curve X z) Y) ⁅X,Y⁆ 0 := by
  have hi : HasDerivAt (fun z : ℂ => (curve X z)⁻¹.val) (-X) 0 := by
    simp_rw [← curve_neg]
    simpa only [neg_smul, one_smul] using!
      (curve_deriv X).scomp_of_eq (0 : ℂ) (hasDerivAt_id' (0 : ℂ)).neg (by simp)
  have h := ((curve_deriv X).mul_const Y).mul hi
  change HasDerivAt _ (X * Y - Y * X) _
  simpa only [curve_zero, Units.val_one, inv_one, mul_one, one_mul, mul_neg, sub_eq_add_neg] using! h

theorem bracket_mem (ha : Algebraic G) (S : Submodule ℂ (Mat n))
    (hs : ∀ a ∈ G, ∀ Z ∈ S, adj a Z ∈ S) (hx : Tangent G X) (hy : Y ∈ S) : ⁅X,Y⁆ ∈ S :=
  deriv_mem S (fun t => hs _ (curve_mem ha hx t) Y hy) (adj_deriv X Y)

def lie (ha : Algebraic G) : LieSubalgebra ℂ (Mat n) where
  toSubmodule := space ha
  lie_mem' := bracket_mem ha (space ha) (fun _ h _ => adj_self ha h)

theorem adj_trace (a : ComplexGL n) (X Y : Mat n) :
    (adj a X * Y).trace = (X * adj a⁻¹ Y).trace := by
  rw [adj, adj, inv_inv, Matrix.trace_mul_comm (a.val * X * a⁻¹.val) Y,
    Matrix.trace_mul_cycle' Y (a.val * X) a⁻¹.val]
  simp only [← mul_assoc]
  rw [Matrix.trace_mul_comm _ X]
  simp only [mul_assoc]

def orthogonal (ha : Algebraic G) : Submodule ℂ (Mat n) where
  carrier := {X | Tangent G X ∧ ∀ Y, Tangent G Y → (X * Y).trace = 0}
  zero_mem' := ⟨(space ha).zero_mem, by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨(space ha).add_mem hx hy, fun Z hz => ?_⟩
    rw [add_mul, Matrix.trace_add, ex Z hz, ey Z hz, add_zero]
  smul_mem' := by
    rintro c X ⟨hx,ex⟩
    refine ⟨(space ha).smul_mem c hx, fun Z hz => ?_⟩
    rw [smul_mul_assoc, Matrix.trace_smul, ex Z hz, smul_zero]

theorem adj_orthogonal (ha : Algebraic G) (a : ComplexGL n) (h : a ∈ G)
    (X : Mat n) (hx : X ∈ orthogonal ha) : adj a X ∈ orthogonal ha :=
  ⟨adj_self ha h hx.1, fun Y hy =>
    (adj_trace a X Y).trans (hx.2 _ (adj_self ha (G.inv_mem h) hy))⟩

def radical (ha : Algebraic G) : LieSubalgebra ℂ (Mat n) where
  toSubmodule := orthogonal ha
  lie_mem' := fun hx hy => bracket_mem ha (orthogonal ha) (adj_orthogonal ha) hx.1 hy

end Langlands.Stabilization.StandardModel.MatrixTangentLie
