import Langlands.Stabilization.StandardModel.RestrictedProductForms

/-! # Linear relations of pure functions on a restricted product -/

noncomputable section
open scoped Classical

namespace Langlands.Stabilization.StandardModel

namespace RestrictedProductForms

variable {I : Type*} {V : I → Type*} [∀ j, Nonempty (V j)] {Y : Type*}

private theorem finite_relation (g : Y → ∀ j, V j → ℂ) (L : ∀ j, (V j → ℂ) →ₗ[ℂ] ℂ)
    (s : Finset Y) (t : Finset I) (c : Y → ℂ)
    (h : ∀ x : ∀ j, V j, ∑ y ∈ s, c y * ∏ j ∈ t, g y j (x j) = 0) :
    ∑ y ∈ s, c y * ∏ j ∈ t, L j (g y j) = 0 := by
  induction t using Finset.induction_on generalizing c with
  | empty => simpa using h (fun j => Classical.arbitrary (V j))
  | @insert j t hj ih =>
    have hz : (∑ y ∈ s, (c y * ∏ k ∈ t, L k (g y k)) • g y j) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have he : ∀ x : ∀ k, V k, ∑ y ∈ s, (c y * g y j u) * ∏ k ∈ t, g y k (x k) = 0 := by
        intro x
        refine Eq.trans (Finset.sum_congr rfl ?_) (h (Function.update x j u))
        intro y _
        rw [Finset.prod_insert hj, Function.update_self, mul_assoc]
        congr 2
        apply Finset.prod_congr rfl
        intro k hk
        rw [Function.update_of_ne (show k ≠ j from fun hkj => hj (hkj ▸ hk))]
      simpa only [mul_right_comm] using ih (fun y => c y * g y j u) he
    have hL := congrArg (L j) hz
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hL
    simpa only [Finset.prod_insert hj, mul_assoc, mul_comm, mul_left_comm] using hL

private theorem extend {B : Type*} (f : Y → B → ℂ) (w : Y → ℂ)
    (h : ∀ c : Y →₀ ℂ, (∑ y ∈ c.support, c y • f y) = 0 →
      ∑ y ∈ c.support, c y * w y = 0) :
    ∃ R : (B → ℂ) →ₗ[ℂ] ℂ, ∀ y, R (f y) = w y := by
  let A := Finsupp.linearCombination ℂ f
  let D := Finsupp.linearCombination ℂ w
  have hk : A.rangeRestrict.ker ≤ D.ker := by
    intro c hc
    have hc' : A c = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
    rw [LinearMap.mem_ker]
    exact h c hc'
  let l := LinearMap.liftOfSurjective A.surjective_rangeRestrict ⟨D, hk⟩
  obtain ⟨R, hR⟩ := l.exists_extend
  refine ⟨R, fun y => ?_⟩
  have he : R (A (Finsupp.single y 1)) = D (Finsupp.single y 1) :=
    (LinearMap.ext_iff.mp hR (A.rangeRestrict (Finsupp.single y 1))).trans
      (LinearMap.equivOfSurjective_apply A.surjective_rangeRestrict hk)
  simpa [A, D, Finsupp.linearCombination_single] using he

end RestrictedProductForms

open RestrictedProductForms

theorem restrictedProductForms : RestrictedProductFormsStatement := by
  intro I V _ B Y T f g hf L hL
  apply extend
  intro c hc
  let t := c.support.biUnion T
  have hsub : ∀ y ∈ c.support, T y ⊆ t := fun _ hy => Finset.subset_biUnion_of_mem T hy
  refine Eq.trans (Finset.sum_congr rfl ?_) (finite_relation g L c.support t c ?_)
  · intro y hy
    exact congrArg (c y * ·) (Finset.prod_subset (hsub y hy) fun j _ hj => hL y j hj)
  · intro x
    obtain ⟨a, ha⟩ := hf t x
    have he := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro y hy
    rw [ha y (hsub y hy)]

end Langlands.Stabilization.StandardModel
