import Langlands.Stabilization.StandardModel.ArthurTensor

/-! # Splitting by restriction to the diagonal and the determinant -/

noncomputable section
set_option autoImplicit false
open scoped Classical Kronecker

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter GlobalGL ArthurPower

namespace ArthurTensor

variable {m n : ℕ}

private def mon (m : ℕ) (a b : ℂ) (i : Fin (m+1)) := a ^ (m - i.val) * b ^ i.val

private def ev (m : ℕ) (a b : ℂ) : Space m →ₗ[ℂ] ℂ where
  toFun x := ∑ i, x i * mon m a b i
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_assoc]

private def test (m n : ℕ) (a b c d : ℂ) : Grid m n →ₗ[ℂ] ℂ where
  toFun x := ∑ ij, x ij * (mon m a b ij.1 * mon n c d ij.2)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_assoc]

private def pair (x : Space m) (y : Space n) : Grid m n := fun ij => x ij.1 * y ij.2

private theorem test_pair (a b c d : ℂ) (x : Space m) (y : Space n) :
    test m n a b c d (pair x y) = ev m a b x * ev n c d y := by
  simp only [test, ev, pair, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem both_pair (g : SL₂) (x : Space m) (y : Space n) :
    both m n g (pair x y) = pair (act m g x) (act n g y) := by
  funext ⟨i,j⟩
  change ((rep m g).val ⊗ₖ (rep n g).val).mulVec (pair x y) (i,j) =
    (rep m g).val.mulVec x i * (rep n g).val.mulVec y j
  simp only [pair, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    change ((rep m g).val i l * (rep n g).val j k) * (x l * y k) = _
    ring

private theorem ev_power (m : ℕ) (a b p q : ℂ) :
    ev m a b (power m p q) = (b*q + a*p)^m := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  simp only [ev, power, mon, LinearMap.coe_mk, AddHom.coe_mk, mul_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

private def u (g : SL₂) (a b : ℂ) := a*g.val 0 0 + b*g.val 1 0
private def v (g : SL₂) (a b : ℂ) := a*g.val 0 1 + b*g.val 1 1

private theorem act_power (ha : ArthurPowerStatement) (m : ℕ) (g : SL₂) (p q : ℂ) :
    act m g (power m p q) =
      power m (g.val 0 0*p + g.val 0 1*q) (g.val 1 0*p + g.val 1 1*q) := (ha m).2.1 g p q

private theorem ev_act (ha : ArthurPowerStatement) (g : SL₂) (a b : ℂ) (x : Space m) :
    ev m a b (act m g x) = ev m (u g a b) (v g a b) x := by
  suffices (ev m a b).comp (act m g) = ev m (u g a b) (v g a b) from DFunLike.congr_fun this x
  apply LinearMap.ext_on_range (ha m).1
  intro t
  rw [LinearMap.comp_apply, act_power ha, ev_power, ev_power]
  unfold u v
  ring

private theorem test_both (ha : ArthurPowerStatement) (g : SL₂) (a b c d : ℂ) (x : Grid m n) :
    test m n a b c d (both m n g x) = test m n (u g a b) (v g a b) (u g c d) (v g c d) x := by
  have expand : ∑ ij, x ij • pair (m := m) (n := n) (Pi.single ij.1 1) (Pi.single ij.2 1) = x := by
    funext ⟨i,j⟩
    simp [Finset.sum_apply, pair, Pi.single_apply, Fintype.sum_prod_type]
  rw [← expand, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun ij _ => by
    rw [map_smul, map_smul, map_smul, both_pair, test_pair, test_pair, ev_act ha, ev_act ha]

open Polynomial in
private theorem detect (x : Space m) (s : ℂ) (h : ∀ t : ℂ, t ≠ s → ev m 1 t x = 0) : x = 0 := by
  let f := ∑ i : Fin (m+1), C (x i) * X ^ i.val
  have hf : f = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton s)).mono ?_
    intro t ht
    change f.eval t = (0 : ℂ[X]).eval t
    simpa [f, eval_finsetSum, ev, mon] using h t ht.2
  funext i
  have he := congrArg (fun g : ℂ[X] => g.coeff i.val) hf
  simpa [f, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff] using he

private theorem separate (x : Grid m n) (h : ∀ b d : ℂ, d ≠ b → test m n 1 b 1 d x = 0) : x = 0 := by
  have rows (b : ℂ) : (fun j : Fin (n+1) => ev m 1 b (fun i => x (i,j))) = 0 := by
    apply detect (m := n) _ b
    intro d hd
    rw [← h b d hd]
    simp only [ev, test, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  funext ⟨i,j⟩
  exact congrFun (detect (m := m) (fun k => x (k,j)) 0 fun b _ => congrFun (rows b) j) i

private def idx (i : Fin (m+1)) (j : Fin (n+1)) : Fin (m+n+1) := ⟨i.val + j.val, by omega⟩

private def high (m n : ℕ) : Space (m+n) →ₗ[ℂ] Grid m n where
  toFun x := fun ij => ((m.choose ij.1.val : ℂ) * n.choose ij.2.val /
    (m+n).choose (ij.1.val + ij.2.val)) * x (idx ij.1 ij.2)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

private theorem high_power (m n : ℕ) (p q : ℂ) :
    high m n (power (m+n) p q) = pair (power m p q) (power n p q) := by
  funext ⟨i,j⟩
  have hn : ((m+n).choose (i.val + j.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i.val + j.val ≤ m+n by omega)).ne'
  simp only [high, LinearMap.coe_mk, AddHom.coe_mk, power, idx, pair]
  rw [show m+n-(i.val+j.val) = m-i.val+(n-j.val) by omega, pow_add, pow_add]
  field_simp

private theorem high_act (ha : ArthurPowerStatement) (m n : ℕ) (g : SL₂) (x : Space (m+n)) :
    high m n (act (m+n) g x) = both m n g (high m n x) := by
  suffices (high m n).comp (act (m+n) g) = (both m n g).comp (high m n) from DFunLike.congr_fun this x
  apply LinearMap.ext_on_range (ha (m+n)).1
  intro t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, act_power ha, high_power, high_power,
    both_pair, act_power ha, act_power ha]

private theorem high_diag (ha : ArthurPowerStatement) (m n : ℕ) (x : Space (m+n)) (b : ℂ) :
    test m n 1 b 1 b (high m n x) = ev (m+n) 1 b x := by
  suffices (test m n 1 b 1 b).comp (high m n) = ev (m+n) 1 b from DFunLike.congr_fun this x
  apply LinearMap.ext_on_range (ha (m+n)).1
  intro t
  rw [LinearMap.comp_apply, high_power, test_pair, ev_power, ev_power, ev_power, pow_add]

private theorem high_parity (m n : ℕ) (x : Space (m+n)) : Parity 0 (high m n x) := by
  intro h
  subst n
  intro i j
  have hij : idx j i = idx i j := Fin.ext (Nat.add_comm _ _)
  simp only [Fin.cast_refl, id_eq, high, LinearMap.coe_mk, AddHom.coe_mk, hij, pow_zero, one_mul]
  rw [Nat.add_comm j.val i.val, mul_comm (m.choose j.val : ℂ)]

private def shift (m n : ℕ) : Grid m n →ₗ[ℂ] Grid (m+1) (n+1) where
  toFun x := ∑ ij, x ij • ((Pi.single (ij.1.castSucc, ij.2.succ) 1 : Grid (m+1) (n+1)) -
    Pi.single (ij.1.succ, ij.2.castSucc) 1)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

private theorem test_single (a b c d : ℂ) (i : Fin (m+1)) (j : Fin (n+1)) :
    test m n a b c d (Pi.single (i,j) 1) = mon m a b i * mon n c d j := by
  simp [test, Pi.single_apply]

private theorem test_shift (a b c d : ℂ) (x : Grid m n) :
    test (m+1) (n+1) a b c d (shift m n x) = (a*d-b*c) * test m n a b c d x := by
  simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_sub,
    smul_eq_mul, test_single]
  simp only [test, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
  simp only [mon, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_add_right,
    show m+1-i.val = m-i.val+1 by omega, show n+1-j.val = n-j.val+1 by omega, pow_succ]
  ring

private theorem shift_both (ha : ArthurPowerStatement) (g : SL₂) (x : Grid m n) :
    shift m n (both m n g x) = both (m+1) (n+1) g (shift m n x) := by
  apply sub_eq_zero.mp
  apply separate
  intro b d _
  rw [map_sub, test_shift, test_both ha, test_both ha, test_shift, sub_eq_zero]
  have det : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two, g.property]
  congr 1
  unfold u v
  linear_combination (b-d) * det

private def flip (x : Grid m m) : Grid m m := fun ij => x (ij.2, ij.1)

private theorem test_flip (b d : ℂ) (x : Grid m m) :
    test m m 1 b 1 d (flip x) = test m m 1 d 1 b x := by
  simp only [test, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, flip]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem shift_parity {j : ℕ} {x : Grid m n} (hx : Parity j x) :
    Parity (j+1) (shift m n x) := by
  intro h
  obtain rfl := Nat.succ.inj h
  have he : flip x = (-1 : ℂ)^j • x := by
    funext ⟨i,k⟩
    exact hx rfl i k
  suffices flip (shift m m x) = (-1 : ℂ)^(j+1) • shift m m x from
    fun i k => congrFun this (i,k)
  apply sub_eq_zero.mp
  apply separate
  intro b d _
  rw [map_sub, test_flip, test_shift, ← test_flip b d x, he, map_smul, map_smul, test_shift,
    smul_eq_mul, smul_eq_mul, pow_succ]
  ring

private theorem high_inj (ha : ArthurPowerStatement) (m n : ℕ) : Function.Injective (high m n) := by
  intro x y h
  apply sub_eq_zero.mp
  apply detect _ 0
  intro b _
  rw [← high_diag ha m n, map_sub, h, sub_self, map_zero]

private theorem shift_inj (m n : ℕ) : Function.Injective (shift m n) := by
  intro x y h
  apply sub_eq_zero.mp
  apply separate
  intro b d hd
  have hz := test_shift 1 b 1 d (x-y)
  rw [map_sub, h, sub_self, map_zero, one_mul, mul_one] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (sub_ne_zero.mpr hd)

private theorem step (ha : ArthurPowerStatement) (m n : ℕ) :
    Function.Bijective (fun z : Space (m+1+(n+1)) × Grid m n =>
      high (m+1) (n+1) z.1 + shift m n z.2) := by
  let f := (high (m+1) (n+1)).coprod (shift m n)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change high (m+1) (n+1) x + shift m n y = 0 at h
    have hx : x = 0 := by
      apply detect _ 0
      intro b _
      have hh := congrArg (test (m+1) (n+1) 1 b 1 b) h
      rw [map_add, high_diag ha, test_shift, one_mul, mul_one, sub_self, zero_mul,
        add_zero, map_zero] at hh
      exact hh
    rw [hx, map_zero, zero_add] at h
    have hy : y = 0 := shift_inj m n (h.trans (map_zero _).symm)
    exact Prod.ext hx hy
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  simp only [Grid, Space, Module.finrank_prod, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  ring

private theorem base (ha : ArthurPowerStatement) (m n : ℕ) (hz : m = 0 ∨ n = 0) : Splits m n 0 := by
  have hh : Function.Bijective (high m n) := by
    refine ⟨high_inj ha m n,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (high_inj ha m n)⟩
    rcases hz with rfl | rfl <;> simp [Space, Grid]
  let _ : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  let f : (j : Fin 1) → Space (degree m n j) →ₗ[ℂ] Grid m n :=
    fun j => by obtain rfl := Subsingleton.elim j 0; exact high m n
  refine ⟨f, ⟨?_,?_⟩,?_,?_⟩
  · intro x y h
    funext j
    obtain rfl := Subsingleton.elim j 0
    apply hh.injective
    change (∑ i : Fin 1, f i (x i)) = ∑ i : Fin 1, f i (y i) at h
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
    exact h
  · intro y
    obtain ⟨x,rfl⟩ := hh.surjective y
    let X : (j : Fin 1) → Space (degree m n j) :=
      fun j => by obtain rfl := Subsingleton.elim j 0; exact x
    refine ⟨X, ?_⟩
    change (∑ j : Fin 1, f j (X j)) = _
    rw [Fin.sum_univ_one]
    rfl
  · intro j
    obtain rfl := Subsingleton.elim j 0
    exact high_act ha m n
  · intro j
    obtain rfl := Subsingleton.elim j 0
    exact high_parity m n

private theorem advance (ha : ArthurPowerStatement) {r : ℕ} (ih : Splits m n r) :
    Splits (m+1) (n+1) (r+1) := by
  let d (j : Fin (r+2)) := degree (m+1) (n+1) j
  let t (j : Fin (r+1)) := d j.succ
  have ht : t = fun j : Fin (r+1) => degree m n j := by
    funext j
    simp [t, d, degree]
  have tail : ∃ f : (j : Fin (r+1)) → Space (t j) →ₗ[ℂ] Grid m n,
      Function.Bijective (fun x : (j : Fin (r+1)) → Space (t j) => ∑ j, f j (x j)) ∧
      (∀ j g v, f j (act (t j) g v) = both m n g (f j v)) ∧
      ∀ (j : Fin (r+1)) v, Parity j (f j v) := by
    rw [ht]
    exact ih
  obtain ⟨f,hf,hg,hp⟩ := tail
  let F : (j : Fin (r+2)) → Space (d j) →ₗ[ℂ] Grid (m+1) (n+1) :=
    Fin.cons (α := fun j => Space (d j) →ₗ[ℂ] Grid (m+1) (n+1))
      (high (m+1) (n+1)) (fun j => (shift m n).comp (f j))
  refine ⟨F, ?_, ?_, ?_⟩
  · let e := Fin.consEquiv (fun j : Fin (r+2) => Space (d j))
    let G := fun x : (j : Fin (r+1)) → Space (t j) => ∑ j, f j (x j)
    have h : Function.Bijective (Prod.map (id : Space (m+1+(n+1)) → _) G) :=
      Function.bijective_id.prodMap hf
    have H := (step ha m n).comp (h.comp e.symm.bijective)
    convert H using 1
    funext x
    rw [Fin.sum_univ_succ]
    change high (m+1) (n+1) (x 0) + (∑ i : Fin (r+1), shift m n (f i (x i.succ))) =
      high (m+1) (n+1) (x 0) + shift m n (∑ i : Fin (r+1), f i (x i.succ))
    rw [map_sum]
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact high_act ha (m+1) (n+1)
    · intro g x
      change shift m n (f i (act (t i) g x)) = both (m+1) (n+1) g (shift m n (f i x))
      rw [hg, shift_both ha]
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact high_parity (m+1) (n+1)
    · exact fun x => shift_parity (hp i x)

private theorem splits (ha : ArthurPowerStatement) (m n : ℕ) : Splits m n (min m n) := by
  induction m generalizing n with
  | zero => simpa using base ha 0 n (Or.inl rfl)
  | succ m ih =>
    cases n with
    | zero => simpa using base ha (m+1) 0 (Or.inr rfl)
    | succ n =>
      rw [show min (m+1) (n+1) = min m n + 1 by omega]
      exact advance ha (ih n)

end ArthurTensor

open ArthurTensor

theorem arthurTensor : ArthurTensorStatement := by
  intro ha
  refine ⟨splits ha, fun m j => ⟨m - j.val, ?_⟩⟩
  rw [ArthurTensor.degree, two_mul]

end Langlands.Stabilization.StandardModel
