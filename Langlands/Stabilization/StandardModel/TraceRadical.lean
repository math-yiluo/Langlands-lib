import Langlands.Stabilization.StandardModel.LoweringGroup
import Mathlib.Algebra.Lie.CartanCriterion

/-! # The trace radical of a reductive matrix group has no nonzero nilpotents -/

noncomputable section
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel.TraceRadical

open Endoscopy.Parameter TangentExp MatrixTangentLie LoweringMatrices LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {X Y : Mat n}

theorem end_nilpotent (h : IsNilpotent X) :
    IsNilpotent (X.toLin' : Module.End ℂ (V n)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, by rw [← Matrix.toLin'_pow, hk, map_zero]⟩

theorem adj_nilpotent (h : IsNilpotent X) (a : ComplexGL n) : IsNilpotent (adj a X) := by
  have e (k : ℕ) : (adj a X) ^ k = adj a (X ^ k) := by
    induction k with
    | zero => simp [adj]
    | succ k ih => rw [pow_succ, pow_succ, ih, adj_product]
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [e,hk]; simp [adj]⟩

theorem trace_zero (ha : Algebraic G) :
    LieModule.traceForm ℂ (radical ha) (V n) = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change LinearMap.trace ℂ (V n) (x.val.toLin'.comp y.val.toLin') = 0
  rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  exact x.property.2 _ y.property.1

theorem bracket_zero (hr : Reductive G) (hx : X ∈ orthogonal hr.1)
    (hy : Y ∈ orthogonal hr.1) : ⁅X,Y⁆ = 0 := by
  let D := derivedSeries ℂ (radical hr.1) 1
  let _ : LieModule.IsNilpotent D (V n) :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero (trace_zero hr.1)
  apply LoweringMatrices.zero (series (n := n) D) hr
  · exact (MatrixTangentLie.lie hr.1).lie_mem hx.1 hy.1
  intro a ha
  rw [adj_lie]
  let x : radical hr.1 := ⟨_,adj_orthogonal hr.1 a ha X hx⟩
  let y : radical hr.1 := ⟨_,adj_orthogonal hr.1 a ha Y hy⟩
  have hd : ⁅x,y⁆ ∈ D :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  exact lower_series D ⟨_,hd⟩ (fun _ => rfl)

def nil (hr : Reductive G) : LieSubalgebra ℂ (Mat n) where
  carrier := {X | X ∈ orthogonal hr.1 ∧ IsNilpotent X}
  zero_mem' := ⟨(orthogonal hr.1).zero_mem, ⟨1,pow_one _⟩⟩
  add_mem' := by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    have hc : Commute X Y := sub_eq_zero.mp (bracket_zero hr hx hy)
    exact ⟨(orthogonal hr.1).add_mem hx hy, hc.isNilpotent_add ex ey⟩
  smul_mem' := by
    rintro c X ⟨hx,ex⟩
    exact ⟨(orthogonal hr.1).smul_mem c hx,ex.smul c⟩
  lie_mem' := by
    intro X Y hx hy
    rw [bracket_zero hr hx.1 hy.1]
    exact ⟨(orthogonal hr.1).zero_mem,⟨1,pow_one _⟩⟩

theorem trivial (hr : Reductive G) (hx : X ∈ orthogonal hr.1) (hn : IsNilpotent X) :
    X = 0 := by
  let _ : LieModule.IsNilpotent (nil hr) (V n) :=
    (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr fun x => end_nilpotent x.property.2
  apply LoweringMatrices.zero (series (n := n) (nil hr)) hr hx.1
  intro a ha
  exact lower_series (nil hr)
    ⟨_,adj_orthogonal hr.1 a ha X hx,adj_nilpotent hn a⟩ (fun _ => rfl)

end Langlands.Stabilization.StandardModel.TraceRadical
