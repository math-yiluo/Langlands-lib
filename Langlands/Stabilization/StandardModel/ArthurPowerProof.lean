import Langlands.Stabilization.StandardModel.ArthurPower

/-! # Pure powers and invariant subspaces -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology
open Filter Polynomial

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter GlobalGL

namespace ArthurPower

variable {m : ℕ}

private theorem detect (x : Space m) (h : ∀ t : ℂ, ∑ i, t ^ i.val * x i = 0) : x = 0 := by
  let f := ∑ i : Fin (m+1), C (x i) * X ^ i.val
  have hf : f = 0 := by
    apply Polynomial.funext
    intro t
    unfold f
    rw [eval_finsetSum, eval_zero]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h t)
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  funext i
  have he := congrArg (fun g : ℂ[X] => g.coeff i.val) hf
  simpa [f, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff] using he

private theorem expand (x : Space m) :
    ∑ i, x i • (Pi.single i 1 : Space m) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem spans (m : ℕ) : Submodule.span ℂ (Set.range (fun t : ℂ => power m 1 t)) = ⊤ := by
  let U := Submodule.span ℂ (Set.range (fun t : ℂ => power m 1 t))
  apply top_unique
  intro x _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro φ hφ
  have he : (fun i : Fin (m+1) => (m.choose i.val : ℂ) * φ (Pi.single i 1)) = 0 := by
    apply detect
    intro t
    have ht := (Submodule.mem_dualAnnihilator φ).mp hφ (power m 1 t)
      (Submodule.subset_span (Set.mem_range_self t))
    rw [← expand (power m 1 t), map_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    simp only [power, one_pow, mul_one, map_smul, smul_eq_mul]
    ring
  have hz (i : Fin (m+1)) : φ (Pi.single i 1) = 0 := by
    have hn : (m.choose i.val : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left hn
  rw [← expand x, map_sum]
  simp [hz]

private theorem first (m : ℕ) (a : SL₂) :
    (rep m a).val.mulVec (Pi.single 0 1) = power m (a.val 0 0) (a.val 1 0) := by
  rw [Matrix.mulVec_single_one]
  funext i
  change arthurEntry m.succPNat a i 0 = _
  simp only [arthurEntry, Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]
  change ((C (a.val 0 0) + C (a.val 1 0) * X) ^ m).coeff i.val = _
  rw [add_comm, add_pow, finsetSum_coeff, Finset.sum_eq_single i.val]
  · rw [coeff_mul_natCast, mul_pow, ← map_pow, ← map_pow, coeff_mul_C, coeff_C_mul_X_pow,
      ite_eq_left rfl]
    unfold power
    ring
  · intro j _ hj
    rw [coeff_mul_natCast, mul_pow, ← map_pow, ← map_pow, coeff_mul_C, coeff_C_mul_X_pow,
      ite_eq_right (Ne.symm hj), zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_range.mpr i.isLt)).elim

private theorem plane (m : ℕ) (b : SL₂) (p q : ℂ) :
    (rep m b).val.mulVec (power m p q) =
      power m (b.val 0 0 * p + b.val 0 1 * q) (b.val 1 0 * p + b.val 1 1 * q) := by
  by_cases h : p = 0 ∧ q = 0
  · rcases h with ⟨rfl,rfl⟩
    by_cases hm : m = 0
    · subst m
      have ha : (rep 0 b).val = 1 := by
        ext i j
        have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst i; subst j
        change arthurEntry (Nat.succPNat 0) b 0 0 = _
        simp [arthurEntry]
      rw [ha]
      simp only [mul_zero, add_zero]
      exact Matrix.one_mulVec _
    have hz : power m 0 0 = 0 := by
      funext i
      by_cases hi : i.val = 0
      · simp [power, hi, zero_pow hm]
      · simp [power, zero_pow hi]
    simp only [mul_zero, add_zero, hz]
    exact Matrix.mulVec_zero _
  have he : ∃ a : SL₂, a.val 0 0 = p ∧ a.val 1 0 = q := by
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun hq => h ⟨hp,hq⟩
      exact ⟨⟨!![p,-q⁻¹;q,0], by simp [Matrix.det_fin_two, hq]⟩, rfl, rfl⟩
    exact ⟨⟨!![p,0;q,p⁻¹], by simp [Matrix.det_fin_two, hp]⟩, rfl, rfl⟩
  obtain ⟨a,rfl,rfl⟩ := he
  rw [← first m a, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, first]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private def upper (t : ℂ) : SL₂ := ⟨!![1,t;0,1], by simp [Matrix.det_fin_two]⟩

private theorem constant_term (x : Space m) (t : ℂ) :
    ((rep m (upper t)).val.mulVec x) 0 = ∑ i, t ^ i.val * x i := by
  change (∑ i : Fin (m+1), arthurEntry m.succPNat (upper t) 0 i * x i) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [arthurEntry, upper, coeff_zero_eq_eval_zero]

private theorem diagonal (x : Space m) {t : ℂ} (ht : t ≠ 0) (i : Fin m.succPNat) :
    (t ^ m • (rep m (Matrix.SpecialLinearGroup.diag2 t⁻¹ (inv_ne_zero ht))).val.mulVec x) i =
      t ^ (2 * i.val) * x i := by
  change t ^ m * (∑ j : Fin m.succPNat, arthurEntry m.succPNat _ i j * x j) = _
  simp only [ArthurBlocks.arthurEntry_diag2, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← mul_assoc]
  congr 1
  rw [inv_zpow, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ ht]
  change t ^ ((m : ℤ) + -(((m+1 : ℕ) : ℤ) - 1 - 2 * i.val)) = _
  rw [← zpow_natCast]
  congr 1
  omega

private theorem simple (m : ℕ) : SimpleFactor (rep m) := by
  intro U hu
  change Submodule ℂ (Space m) at U
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨t,ht⟩ : ∃ t : ℂ, ((rep m (upper t)).val.mulVec x) 0 ≠ 0 := by
    by_contra! h'
    apply hne
    exact detect x fun t => (constant_term x t).symm.trans (h' t)
  let y : Space m := (rep m (upper t)).val.mulVec x
  have hy : y ∈ U := hu _ _ hx
  have he : y 0 • (Pi.single 0 1 : Space m) ∈ U := by
    let f : ℂ → Space m := fun z i => z ^ (2 * i.val) * y i
    have hf : Continuous f := by unfold f; fun_prop
    have hz : f 0 = y 0 • (Pi.single 0 1 : Space m) := by
      funext i
      by_cases hi : i = 0
      · subst i; simp [f]
      · have hn : 2 * i.val ≠ 0 := mul_ne_zero (by decide) (fun h => hi (Fin.ext h))
        simp [f, hi, zero_pow hn]
    rw [← hz]
    apply U.closed_of_finiteDimensional.mem_of_tendsto
      (hf.continuousWithinAt (s := ({0} : Set ℂ)ᶜ) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have hne' : z ≠ 0 := hz'
    rw [show f z = _ from (funext (diagonal y hne')).symm]
    exact U.smul_mem _ (hu _ _ hy)
  have he₀ : (Pi.single 0 1 : Space m) ∈ U := by
    have hn : y 0 ≠ 0 := ht
    simpa only [inv_smul_smul₀ hn] using U.smul_mem (y 0)⁻¹ he
  change U = (⊤ : Submodule ℂ (Space m))
  apply top_unique
  rw [← spans m]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  let a : SL₂ := ⟨!![1,0;z,1], by simp [Matrix.det_fin_two]⟩
  change power m (a.val 0 0) (a.val 1 0) ∈ U
  rw [← first]
  exact hu _ _ he₀

private theorem central (m : ℕ) :
    (rep m (-1)).val = (-1 : ℂ) ^ m • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) := by
  have he : (-1 : SL₂) = Matrix.SpecialLinearGroup.diag2 (-1 : ℂ) (by simp) := by
    ext i j
    rw [Matrix.SpecialLinearGroup.diag2_coe']
    fin_cases i <;> fin_cases j <;> simp
  rw [he]
  ext i j
  rw [rep, arthurHom_apply, ArthurBlocks.arthurEntry_diag2]
  change (if i = j then (-1 : ℂ) ^ (((m+1 : ℕ) : ℤ) - 1 - 2 * j.val) else 0) =
    (-1 : ℂ) ^ m * (if i = j then 1 else 0)
  split
  · rw [mul_one, zpow_sub₀ (by simp), mul_comm (2 : ℤ), zpow_mul',
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, div_one]
    simp
  · simp

end ArthurPower

open ArthurPower

theorem arthurPower : ArthurPowerStatement := fun m => ⟨spans m, plane m, simple m, central m⟩

end Langlands.Stabilization.StandardModel
