import Langlands.Stabilization.Vanishing.IteratedSplitting

/-! # Expansion along a chain of stable splittings -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.Vanishing

private theorem transfer_bijective {X Y A B : Type} {f : X → Y} {g : A → B}
    (hf : Function.Bijective f) (h : Coordinates f g) : Function.Bijective g := by
  obtain ⟨u, v, he⟩ := h
  have e : g = v ∘ f ∘ u.symm := by
    ext x
    simpa using (he (u.symm x)).symm
  exact e.symm ▸ v.bijective.comp (hf.comp u.symm.bijective)

private theorem refine_bijective {A B : PartialDiagonal} (b : BinaryStep A B)
    (h : Function.Bijective A.diag) (he : b.e ≠ 0) : Function.Bijective B.diag := by
  have hd : b.d ≠ 0 := by
    intro hz
    exact he (by simp [BinaryStep.e, hz])
  let e := Equiv.prodCongr (Equiv.refl b.rest)
    (Equiv.ofBijective _ (b.support hd))
  apply transfer_bijective h
  refine ⟨b.change, (b.before.trans e).trans b.after.symm, fun x => ?_⟩
  apply b.after.injective
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (b.square x).symm

namespace SplittingChain
variable (C : SplittingChain)

private theorem active (k : ℕ) (i : C.I k) (hi : C.coeff k i ≠ 0) :
    Function.Bijective (C.space k i).diag := by
  induction k with
  | zero =>
    have : i = C.root := by by_contra hn; simp [coeff, hn] at hi
    subst i
    exact C.initial
  | succ k ih =>
    rw [coeff] at hi
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hp := ih j (left_ne_zero_of_mul hj)
    have hf := right_ne_zero_of_mul hj
    unfold factor at hf
    split at hf
    · exact (hf rfl).elim
    · exact refine_bijective _ hp hf

private theorem expand (value : ∀ k, C.I k → ℂ) (h : C.Recursion value)
    (k : ℕ) (hk : k ≤ C.depth) : value 0 C.root = ∑ i, C.coeff k i * value k i := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [ih (Nat.le_of_succ_le hk)]
    simp_rw [coeff, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ (α := C.I (k+1)))]
    exact Finset.sum_congr rfl fun i _ => by rw [h k hk i, Finset.mul_sum]

end SplittingChain

theorem iteratedSplitting (C : SplittingChain) : IteratedSplittingStatement C :=
  ⟨fun value h => C.expand value h _ le_rfl,
    fun i hi _ _ _ h => transfer_bijective (C.active C.depth i hi) h⟩

end Langlands.Stabilization.Vanishing
