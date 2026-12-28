import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Units

/-! A cyclic grading lemma for eigenvalues of finite order automorphisms. -/
namespace Langlands.Stabilization.StandardModel.CyclicGrades

variable {m k : ℕ} {a b : ℂ}

theorem primitive_lift (hk : 0 < k) (hm : 0 < m) (hb : IsPrimitiveRoot b m) :
    ∃ x : ℂ, IsPrimitiveRoot x (k*m) ∧ x^k = b := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hn := Nat.mul_pos hk hm
  let _ : NeZero (k*m) := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (k*m) := ⟨_,Complex.isPrimitiveRoot_exp _ hn.ne'⟩
  have hz' : IsPrimitiveRoot (z^k) m := hz.pow hn rfl
  obtain ⟨i,_,hi⟩ := hz'.eq_pow_of_pow_eq_one hb.pow_eq_one
  have hc : i.Coprime m := (hz'.pow_iff_coprime hm i).mp (hi.symm ▸ hb)
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective (dvd_mul_left m k) (ZMod.unitOfCoprime i hc)
  have he : (u : ZMod (k*m)).val ≡ i [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff,← ZMod.coe_unitOfCoprime i hc,← hu,ZMod.unitsMap_val,
      ZMod.cast_eq_val]
  refine ⟨_,hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u),?_⟩
  rw [pow_right_comm]
  exact (pow_eq_pow_of_modEq he hz'.pow_eq_one).trans hi

theorem orbit (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    ∃ i < orderOf a, a^i*b = 1 ∨ orderOf a < orderOf (a^i*b) := by
  let k := orderOf a
  have hk : 0 < k := ha.orderOf_pos
  let _ : NeZero k := ⟨hk.ne'⟩
  have ha' : IsPrimitiveRoot a k := IsPrimitiveRoot.orderOf a
  by_cases he : b^k = 1
  · obtain ⟨i,hik,hi⟩ := ha'.eq_pow_of_pow_eq_one (show (b⁻¹)^k = 1 by rw [inv_pow,he,inv_one])
    exact ⟨i,hik,Or.inl (by rw [hi,inv_mul_cancel₀ hb.isUnit.ne_zero])⟩
  · have hm := (hb.pow (n := k)).orderOf_pos
    obtain ⟨x,hx,hx'⟩ := primitive_lift hk hm (IsPrimitiveRoot.orderOf (b^k))
    obtain ⟨i,hik,hi⟩ := ha'.eq_pow_of_pow_eq_one (show (x/b)^k = 1 by
      rw [div_pow,hx',div_self (pow_ne_zero _ hb.isUnit.ne_zero)])
    refine ⟨i,hik,Or.inr ?_⟩
    rw [hi,div_mul_cancel₀ _ hb.isUnit.ne_zero,← hx.eq_orderOf]
    have ho : orderOf (b^k) ≠ 1 := mt orderOf_eq_one_iff.mp he
    exact lt_mul_of_one_lt_right hk (by omega)

end Langlands.Stabilization.StandardModel.CyclicGrades
