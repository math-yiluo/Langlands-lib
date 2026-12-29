import Langlands.TraceFormula.Local.ConstantTerm.FieldReal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

noncomputable section

open Set
open scoped ComplexConjugate NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

universe u

variable {E : Type} [RCLike E]

private theorem unitary_compact (E : Type) [RCLike E] [ProperSpace E] :
    CompactSpace (Matrix.unitaryGroup (Fin 2) E) := by
  let B : Set (Matrix (Fin 2) (Fin 2) E) := {a | ∀ i j, a i j ∈ Metric.closedBall 0 1}
  have hB : IsCompact B := isCompact_pi_infinite (fun _ : Fin 2 =>
    isCompact_pi_infinite (fun _ : Fin 2 => isCompact_closedBall (0 : E) 1))
  apply isCompact_iff_compactSpace.mp
  refine hB.of_isClosed_subset isClosed_unitary ?_
  intro a ha i j
  simpa [Metric.mem_closedBall] using entry_norm_bound_of_unitary ha i j

private theorem unitary_pair (x y : E) :
    ∃ a b : E, a * conj a + b * conj b = 1 ∧ x * a + y * b = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨1, 0, by simp, by simp [h.1]⟩
  let r := Real.sqrt (‖y‖ ^ 2 + ‖x‖ ^ 2)
  have hp : 0 < ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h ⟨hx, hy⟩
      positivity
    · positivity
  have hr : (r : E) ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hp).ne'
  have hr' : (r : E) * r = (‖y‖ : E) ^ 2 + (‖x‖ : E) ^ 2 := by
    rw [← sq, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_add, Real.sq_sqrt hp.le]
  refine ⟨y / r, -(x / r), ?_, by ring⟩
  rw [map_neg, neg_mul_neg, map_div₀, map_div₀, RCLike.conj_ofReal, div_mul_div_comm,
    div_mul_div_comm, ← add_div, RCLike.mul_conj, RCLike.mul_conj, ← hr', div_self (mul_ne_zero hr hr)]

private theorem unitary_column (x y : E) :
    ∃ k : Matrix.unitaryGroup (Fin 2) E, x * k.val 0 0 + y * k.val 1 0 = 0 := by
  obtain ⟨a, b, h, hxy⟩ := unitary_pair x y
  let A : Matrix (Fin 2) (Fin 2) E := !![a, -conj b; b, conj a]
  suffices ha : A ∈ Matrix.unitaryGroup (Fin 2) E from ⟨⟨A, ha⟩, hxy⟩
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      ← starRingEnd_apply] <;> first | ring1 | linear_combination h

private theorem column_of_rclike {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [ProperSpace E] (e : E ≃+* F) (he : Continuous e) :
    ∃ K : Subgroup (GL (Fin 2) F), IsCompact (K : Set (GL (Fin 2) F)) ∧
      ∀ x y : F, ∃ k ∈ K, x * k.val 0 0 + y * k.val 1 0 = 0 := by
  let φ : Matrix.unitaryGroup (Fin 2) E →* GL (Fin 2) F :=
    (Matrix.GeneralLinearGroup.map e.toRingHom).comp Unitary.toUnits
  have hc : Continuous φ := by
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_matrix fun i j => he.comp (continuous_subtype_val.matrix_elem i j)
    · exact continuous_matrix fun i j => he.comp (continuous_subtype_val.star.matrix_elem i j)
  let : CompactSpace (Matrix.unitaryGroup (Fin 2) E) := unitary_compact E
  refine ⟨φ.range, isCompact_range hc, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨k, hk⟩ := unitary_column x y
  refine ⟨φ k, ⟨k, rfl⟩, ?_⟩
  change e x * e (k.val 0 0) + e y * e (k.val 1 0) = 0
  rw [← map_mul, ← map_mul, ← map_add, hk, map_zero]

/-- Existence of the split chart over nondiscrete fields and the normalized
constant term and discriminant formulas for every such chart. -/
theorem glTwo : GLTwoStatement.{u} := by
  apply glTwo_of_column
  intro F _ _ _ _ _ _ _ _ hnd
  by_cases hb : ∃ D : ℝ≥0, ∀ n : ℕ, scale (n : F) ≤ D
  · obtain ⟨D, hd⟩ := hb
    obtain ⟨R, hR, hr⟩ := compact_ring_of_nat_bound hnd hd
    exact column_of_ring R hR hr
  push Not at hb
  rcases real_or_complex hnd hb with ⟨e, he⟩ | ⟨e, he⟩
  · exact column_of_rclike e he
  · exact column_of_rclike e he

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
