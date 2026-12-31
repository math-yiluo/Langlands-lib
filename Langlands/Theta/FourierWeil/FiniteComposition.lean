import Langlands.Theta.FourierWeil.Finite

/-! # The cyclic quadratic sum of three finite Fourier operators -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L M N : Submodule k V}

/-- Left multiplication by the lift of `a` inside the argument of the induced function. -/
def shift (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (a : V) (f : V → ℂ) (z : V) : ℂ :=
  ψ (⅟2 * η a z) * f (a + z)

theorem shift_shift (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (a b : V) (f : V → ℂ) :
    shift η ψ a (shift η ψ b f) = ψ (⅟2 * η b a) • shift η ψ (a + b) f := by
  ext z
  simp only [shift, map_add, LinearMap.add_apply, mul_add, AddChar.map_add_eq_mul,
    Pi.smul_apply, smul_eq_mul, add_assoc, add_left_comm b a]
  ring

theorem shift_fixed (ha : η.IsAlt) (f : lagrangianEquivariantSubmodule η ψ L)
    {a : V} (haL : a ∈ L) : shift η ψ a f.val = f.val := by
  have hf : IsLagrangianEquivariant η ψ L f.val := f.property
  ext z
  rw [shift, hf a haL, ← mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add,
    ← ha.neg_eq a z, add_neg_cancel, mul_zero, AddChar.map_zero_eq_one, one_mul]

theorem shift_commute_fixed (ha : η.IsAlt) (f : lagrangianEquivariantSubmodule η ψ L)
    (a : L) (w : V) :
    shift η ψ a (shift η ψ w f.val) = ψ (η w a) • shift η ψ w f.val := by
  have h : shift η ψ w f.val = ψ (⅟2 * η a w) • shift η ψ (a + w) f.val := by
    simpa only [shift_fixed ha f a.property, add_comm w] using shift_shift η ψ w a f.val
  rw [shift_shift, h, smul_smul, ← AddChar.map_add_eq_mul, ← ha.neg_eq w a.val]
  have htwo : ⅟(2 : k) * η w a + ⅟2 * η w a = η w a := by
    rw [← two_mul, ← mul_assoc, mul_invOf_self, one_mul]
  rw [mul_neg, show η w a + -(⅟2 * η w a) = ⅟2 * η w a by
    rw [← sub_eq_add_neg]; exact (eq_sub_iff_add_eq.mpr htwo).symm]

variable [Finite V]

theorem raw_eq_sum_shift (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ)
    (M : Submodule k V) [Fintype M] (f : V → ℂ) :
    raw η ψ M f = ∑ b : M, shift η ψ b f := by
  ext z
  rw [raw_apply, Finset.sum_apply]
  rfl

theorem raw_shift (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (f : lagrangianEquivariantSubmodule η ψ L) (w : V) [Fintype L] :
    raw η ψ L (shift η ψ w f.val) = (∑ a : L, ψ (η w a)) • f.val := by
  rw [raw_eq_sum_shift]
  simp only [shift_commute_fixed ha f, ← Finset.sum_smul]
  by_cases hw : w ∈ L
  · rw [shift_fixed ha f hw]
  have hs : (∑ a : L, ψ (η w a)) = 0 := by
    let χ := ψ.compAddMonoidHom ((η w).comp L.subtype).toAddMonoidHom
    change ∑ a : L, χ a = 0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hχ
    have he : ∀ l ∈ L, η w l = 0 := (mem_charOrthogonal_submodule η hψ L).mp (by
      intro l hl
      exact DFunLike.congr_fun hχ (⟨l,hl⟩ : L))
    apply hw
    have hw' : w ∈ L.orthogonalBilin η := fun l hl => ha.eq_iff.mp (he l hl)
    rwa [hL] at hw'
  rw [hs, zero_smul, zero_smul]

/-- The full cyclic quadratic sum before multiplication by the three weights. -/
def tripleSum (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ) (L M N : Submodule k V) : ℂ :=
  letI := Fintype.ofFinite (L × M × N)
  ∑ x : L × M × N, ψ (⅟2 * maslovForm η L M N x)

theorem tripleSum_apply (η : LinearMap.BilinForm k V) (ψ : AddChar k ℂ)
    (L M N : Submodule k V) [ft : Fintype (L × M × N)] :
    tripleSum η ψ L M N = ∑ x : L × M × N, ψ (⅟2 * maslovForm η L M N x) := by
  rw [Subsingleton.elim ft (Fintype.ofFinite (L × M × N))]
  rfl

private def signedDouble (k : Type u) [Field k] [Invertible (2 : k)]
    (W : Type u) [AddCommGroup W] [Module k W] : Equiv.Perm W where
  toFun a := -(2 : k) • a
  invFun a := -(⅟(2 : k)) • a
  left_inv a := by simp only [smul_smul, neg_mul_neg, invOf_mul_self, one_smul]
  right_inv a := by simp only [smul_smul, neg_mul_neg, mul_invOf_self, one_smul]

omit [Finite V] in
private theorem phase_change (ha : η.IsAlt) (a : L) (m : M) (n : N) :
    ⅟2 * maslovForm η L M N (signedDouble k L a, m, -n) =
      ⅟2 * η n m + η (m.val + n.val) a := by
  change ⅟2 * maslovForm η L M N (-(2 : k) • a, m, -n) = _
  simp only [maslovForm_apply, Submodule.coe_smul_of_tower, Submodule.coe_neg, map_neg,
    LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_add, LinearMap.add_apply, ha.neg_eq]
  have htwo : ⅟(2 : k) * 2 = 1 := invOf_mul_self _
  rw [← ha.neg_eq m.val a.val, ← ha.neg_eq n.val a.val]
  linear_combination (η m a + η n a) * htwo

theorem tripleSum_eq (ha : η.IsAlt) (ψ : AddChar k ℂ) (L M N : Submodule k V)
    [Fintype L] [Fintype M] [Fintype N] :
    tripleSum η ψ L M N = ∑ m : M, ∑ n : N, ψ (⅟2 * η n m) *
      ∑ a : L, ψ (η (m.val + n.val) a) := by
  rw [tripleSum_apply]
  have e : (∑ x : L × M × N, ψ (⅟2 * maslovForm η L M N x)) =
      ∑ x : L × M × N, ψ (⅟2 * η x.2.2 x.2.1) * ψ (η (x.2.1.val + x.2.2.val) x.1) := by
    symm
    refine Fintype.sum_equiv ((signedDouble k L).prodCongr
      ((Equiv.refl M).prodCongr (Equiv.neg N))) _ _ fun ⟨a,m,n⟩ => ?_
    change ψ (⅟2 * η n m) * ψ (η (m.val + n.val) a) =
      ψ (⅟2 * maslovForm η L M N (signedDouble k L a, m, -n))
    rw [phase_change ha, AddChar.map_add_eq_mul]
  rw [e, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]

theorem raw_triple (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (M N : Submodule k V) (f : lagrangianEquivariantSubmodule η ψ L) :
    raw η ψ L (raw η ψ M (raw η ψ N f.val)) = tripleSum η ψ L M N • f.val := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite N
  rw [raw_eq_sum_shift η ψ N, map_sum, map_sum, tripleSum_eq ha, Finset.sum_comm]
  simp only [raw_eq_sum_shift η ψ M, map_sum, shift_shift, map_smul, raw_shift ha hψ hL f,
    smul_smul]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_smul]

theorem fourier_triple (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (hN : IsLagrangian η N)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    fourier ha ψ hL M (fourier ha ψ hM N (fourier ha ψ hN L f)) =
      ((weight L M : ℂ) * weight M N * weight N L * tripleSum η ψ L M N) • f := by
  apply Subtype.ext
  simp only [fourier_val, map_smul, raw_triple ha hψ hL M N f, smul_smul, mul_assoc]
  rfl

end Langlands.Theta.FourierWeil

end
