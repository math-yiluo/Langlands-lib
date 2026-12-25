import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylSpan

/-! # Algebraic separation of the Weyl span by rank-one sums -/

open scoped ComplexConjugate
open Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

private theorem span_of_commutes {W : Type u} [Group W] [Fintype W] {V : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : WeylAction W V)
    (T : Module.End ℂ V) (h : ∀ v y x, T (U.rankSum v y x) = U.rankSum v y (T x)) :
    T ∈ Submodule.span ℂ (Set.range U.op) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  have hz (a : W) : φ (U.op a) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span ⟨a, rfl⟩)
  let c (a : W) := φ (T * U.op a)
  have rel : ∑ a : W, conj (c a) • U.op a = 0 := by
    apply LinearMap.ext
    intro y
    apply ext_inner_right ℂ
    intro x
    have e : ∑ a : W, inner ℂ (U.op a y) x • (T * U.op a) =
        ∑ a : W, inner ℂ (U.op a y) (T x) • U.op a := by
      apply LinearMap.ext
      intro v
      simpa only [WeylAction.rankSum, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, Module.End.mul_apply] using h v y x
    have he := congrArg φ e
    simp only [map_sum, map_smul, hz, mul_zero, Finset.sum_const_zero, smul_eq_mul] at he
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, sum_inner,
      inner_smul_left, starRingEnd_apply, star_star, inner_zero_left]
    simpa only [c, mul_comm] using he
  have eq := congrArg (fun A : Module.End ℂ V => φ (T * A)) rel
  have norm_sum : ∑ a : W, Complex.normSq (c a) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_zero,
      map_zero] at eq
    simpa only [← Complex.mul_conj, c, mul_comm] using eq
  have h1 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      norm_sum 1 (Finset.mem_univ _))
  simpa only [c, U.one, mul_one] using h1

theorem weylSpan : WeylSpanStatement.{u, v, w} := by
  intro W _ _ V _ _ U
  refine ⟨span_of_commutes U, ?_⟩
  intro G _ _ _ _ _ _ _ μ _ Ξ σ hw ρ hρ hTρ hD T hT
  apply span_of_commutes U T
  intro v y x
  obtain ⟨f, hf⟩ := hD v y
  let A : ρ.IntertwiningMap ρ :=
    { toLinearMap := T
      isIntertwining' := fun g => LinearMap.ext (hT g) }
  rw [← hf, ← hf]
  exact schwartzAction_intertwining hw hρ hρ hTρ hTρ A f x

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
