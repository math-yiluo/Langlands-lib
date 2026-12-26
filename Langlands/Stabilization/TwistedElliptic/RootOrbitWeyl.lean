import Langlands.Stabilization.TwistedElliptic.RootOrbit

/-! # The dual twist and the reflection attached to an orthogonal orbit -/

noncomputable section

open Function

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit

set_option autoImplicit false

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The product `f 0 * f 1 * ⋯ * f (m - 1)` of permutations. -/
def prodPerm {κ : Type*} (f : ℕ → Equiv.Perm κ) : ℕ → Equiv.Perm κ
  | 0 => 1
  | m + 1 => prodPerm f m * f m

namespace Twist

variable {P : RootDatum ι X Y} (T : Twist P) [Fintype ι]

/-! ### The dual twist -/

theorem copolarization_pairing (j : ι) :
    2 * P.toLinearMap (P.CoPolarization T.ν) (P.coroot j) =
      P.CorootForm (P.coroot j) (P.coroot j) * P.toLinearMap (P.root j) T.ν := by
  have h := congrArg (P.toLinearMap.flip T.ν) (P.corootForm_self_smul_root j)
  simp only [map_smul, map_nsmul, LinearMap.flip_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, RootPairing.toLinearMap_apply_CoPolarization] at h
  rw [RootPairing.toLinearMap_apply_CoPolarization]
  have := rootForm_comm (P := P.flip) T.ν (P.coroot j)
  change P.CorootForm T.ν (P.coroot j) = P.CorootForm (P.coroot j) T.ν at this
  rw [this]
  linarith

theorem corootForm_pos (j : ι) : 0 < P.CorootForm (P.coroot j) (P.coroot j) :=
  rootForm_root_pos (P := P.flip) j

theorem flip_pos_iff (j : ι) :
    0 < P.toLinearMap (P.CoPolarization T.ν) (P.coroot j) ↔
      0 < P.toLinearMap (P.root j) T.ν := by
  have h := T.copolarization_pairing j
  have hB := corootForm_pos (P := P) j
  constructor
  · intro h0
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  · intro h0
    nlinarith

theorem flip_ne (j : ι) : P.toLinearMap (P.CoPolarization T.ν) (P.coroot j) ≠ 0 := by
  intro h0
  have h := T.copolarization_pairing j
  rw [h0, mul_zero] at h
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · exact absurd h1 (corootForm_pos (P := P) j).ne'
  · exact T.ν_ne j h1

/-- The same twist on the dual root datum, with the regular element `CoPolarization ν`. -/
def flip : Twist P.flip where
  σ := T.σ
  θ := T.θ'
  θ' := T.θ
  root_σ := T.coroot_σ
  coroot_σ := T.root_σ
  pairing_θ x y := T.pairing_θ y x
  ν := P.CoPolarization T.ν
  ν_ne i := T.flip_ne i
  ν_σ i := (T.flip_pos_iff (T.σ i)).trans ((T.ν_σ i).trans (T.flip_pos_iff i).symm)

theorem flip_σ : T.flip.σ = T.σ := rfl

theorem flip_per (a : ι) : T.flip.per a = T.per a := rfl

theorem flip_N (a : ι) : T.flip.N a = T.Nc a := rfl

theorem flip_Nc (a : ι) : T.flip.Nc a = T.N a := rfl

theorem pairing_N_self (a : ι) : P.toLinearMap (T.N a) (P.coroot a) = T.S a := by
  have h := T.per_mul_pairing_N a a
  have hp : (0 : ℤ) < T.per a := by exact_mod_cast T.per_pos a
  exact mul_left_cancel₀ hp.ne' h

theorem flip_S (a : ι) : T.flip.S a = T.S a := T.pairing_N_self a

theorem flip_c (a : ι) : T.flip.c a = T.c a := rfl

/-! ### Negatives -/

omit [Fintype ι] in
theorem root_pow_neg (a : ι) (n : ℕ) :
    P.root ((T.σ ^ n) (P.reflectionPerm a a)) = -P.root ((T.σ ^ n) a) := by
  rw [T.root_pow, root_neg_self, map_neg, ← T.root_pow]

omit [Fintype ι] in
theorem per_neg (a : ι) : T.per (P.reflectionPerm a a) = T.per a := by
  have key : ∀ n, (T.σ ^ n) (P.reflectionPerm a a) = P.reflectionPerm a a ↔ (T.σ ^ n) a = a := by
    intro n
    rw [← P.root.injective.eq_iff, ← P.root.injective.eq_iff, T.root_pow_neg, root_neg_self,
      neg_inj]
  apply Nat.dvd_antisymm
  · exact (T.pow_eq_self_iff _ _).mp ((key _).mpr (T.pow_per a))
  · exact (T.pow_eq_self_iff _ _).mp ((key _).mp (T.pow_per _))

omit [Fintype ι] in
theorem N_neg (a : ι) : T.N (P.reflectionPerm a a) = -T.N a := by
  unfold N
  rw [T.per_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => T.root_pow_neg a j

theorem Nc_neg (a : ι) : T.Nc (P.reflectionPerm a a) = -T.Nc a :=
  T.flip.N_neg a

theorem S_neg (a : ι) : T.S (P.reflectionPerm a a) = T.S a := by
  unfold S
  rw [T.Nc_neg, root_neg_self]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem root_c_neg (a : ι) (hS : T.S a = 1) :
    P.root (T.c (P.reflectionPerm a a)) = -P.root (T.c a) := by
  have hS' : T.S (P.reflectionPerm a a) = 1 := by rw [T.S_neg, hS]
  rw [T.root_c _ hS', T.root_c a hS, T.per_neg, root_neg_self, T.root_pow_neg, neg_add]

/-! ### The reflection attached to an orthogonal orbit -/

/-- The product of the reflections in the first `m` roots of the orbit of `c`. -/
def wPerm (c : ι) (m : ℕ) : Equiv.Perm ι :=
  prodPerm (fun i => P.reflectionPerm ((T.σ ^ i) c)) m

/-- The product of the reflections in all roots of the orbit of `c`. -/
def W (c : ι) : Equiv.Perm ι := T.wPerm c (T.per c)

theorem flip_W (c : ι) : T.flip.W c = T.W c := rfl

omit [Fintype ι] in
theorem pairing_reflectionPerm_reflectionPerm (k x y : ι) :
    P.pairing (P.reflectionPerm k x) (P.reflectionPerm k y) = P.pairing x y := by
  rw [RootPairing.pairing_reflectionPerm, RootPairing.reflectionPerm_self]

omit [Fintype ι] in
theorem pairing_wPerm (c : ι) (m : ℕ) (x y : ι) :
    P.pairing (T.wPerm c m x) (T.wPerm c m y) = P.pairing x y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    change P.pairing (T.wPerm c m (P.reflectionPerm ((T.σ ^ m) c) x))
      (T.wPerm c m (P.reflectionPerm ((T.σ ^ m) c) y)) = _
    rw [ih, pairing_reflectionPerm_reflectionPerm]

omit [Fintype ι] in
theorem pairing_W (c x y : ι) : P.pairing (T.W c x) (T.W c y) = P.pairing x y :=
  T.pairing_wPerm c _ x y

theorem pow_ne_pow (c : ι) {i m : ℕ} (h : i < m) (hm : m < T.per c) :
    (T.σ ^ m) c ≠ (T.σ ^ i) c := by
  intro he
  have h1 : (T.σ ^ (m - i)) ((T.σ ^ i) c) = (T.σ ^ i) c := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le, he]
  exact T.pow_ne_self (a := (T.σ ^ i) c) (i := m - i) (by omega) (by rw [T.per_pow]; omega) h1

theorem root_wPerm (c : ι) (hS : T.S c = 2) (b : ι) (m : ℕ) (hm : m ≤ T.per c) :
    P.root (T.wPerm c m b) =
      P.root b - ∑ i ∈ Finset.range m, P.pairing b ((T.σ ^ i) c) • P.root ((T.σ ^ i) c) := by
  induction m generalizing b with
  | zero => simp [wPerm, prodPerm]
  | succ m ih =>
    have hm' : m ≤ T.per c := by omega
    change P.root (T.wPerm c m (P.reflectionPerm ((T.σ ^ m) c) b)) = _
    rw [ih _ hm', Finset.sum_range_succ, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_root]
    have hp : ∀ i ∈ Finset.range m,
        P.pairing (P.reflectionPerm ((T.σ ^ m) c) b) ((T.σ ^ i) c) •
            P.root ((T.σ ^ i) c) = P.pairing b ((T.σ ^ i) c) • P.root ((T.σ ^ i) c) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [pairing_def (P.reflectionPerm ((T.σ ^ m) c) b), RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_root, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, ← pairing_def, ← pairing_def,
        T.S_two_orth' c hS m i (T.pow_ne_pow c hi (by omega)), smul_zero, sub_zero]
    rw [Finset.sum_congr rfl hp]
    abel

theorem coroot_wPerm (c : ι) (hS : T.S c = 2) (b : ι) (m : ℕ) (hm : m ≤ T.per c) :
    P.coroot (T.wPerm c m b) =
      P.coroot b - ∑ i ∈ Finset.range m, P.pairing ((T.σ ^ i) c) b • P.coroot ((T.σ ^ i) c) :=
  T.flip.root_wPerm c (by rw [T.flip_S]; exact hS) b m hm

theorem root_W (c : ι) (hS : T.S c = 2) (b : ι) :
    P.root (T.W c b) =
      P.root b - ∑ i ∈ Finset.range (T.per c), P.pairing b ((T.σ ^ i) c) • P.root ((T.σ ^ i) c) :=
  T.root_wPerm c hS b _ le_rfl

theorem coroot_W (c : ι) (hS : T.S c = 2) (b : ι) :
    P.coroot (T.W c b) = P.coroot b -
      ∑ i ∈ Finset.range (T.per c), P.pairing ((T.σ ^ i) c) b • P.coroot ((T.σ ^ i) c) :=
  T.coroot_wPerm c hS b _ le_rfl

theorem W_σ (c : ι) (hS : T.S c = 2) (b : ι) : T.σ (T.W c b) = T.W c (T.σ b) := by
  apply P.root.injective
  rw [T.root_σ, T.root_W c hS, T.root_W c hS, map_sub, map_sum, T.root_σ]
  congr 1
  have h : ∑ i ∈ Finset.range (T.per c),
      P.pairing (T.σ b) ((T.σ ^ (i + 1)) c) • P.root ((T.σ ^ (i + 1)) c) =
      ∑ i ∈ Finset.range (T.per c), P.pairing (T.σ b) ((T.σ ^ i) c) • P.root ((T.σ ^ i) c) :=
    T.sum_shift' (fun x => P.pairing (T.σ b) x • P.root x) c 1
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← T.root_σ, pow_succ', Equiv.Perm.mul_apply]
  congr 1
  have := T.pairing_σ 1 b ((T.σ ^ i) c)
  rw [pow_one] at this
  exact this.symm

theorem W_pow (c : ι) (hS : T.S c = 2) (n : ℕ) (b : ι) :
    (T.σ ^ n) (T.W c b) = T.W c ((T.σ ^ n) b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, T.W_σ c hS]

theorem pairing_W_orbit (c : ι) (hS : T.S c = 2) (b : ι) {i : ℕ} (hi : i < T.per c) :
    P.pairing (T.W c b) ((T.σ ^ i) c) = -P.pairing b ((T.σ ^ i) c) := by
  rw [pairing_def (T.W c b), T.root_W c hS, map_sub, map_sum, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, LinearMap.smul_apply, ← pairing_def, ← pairing_def, RootPairing.pairing_same,
      smul_eq_mul]
    ring
  · intro j hj hji
    rw [Finset.mem_range] at hj
    have hne : (T.σ ^ j) c ≠ (T.σ ^ i) c := by
      rcases lt_or_gt_of_ne hji with h | h
      · exact (T.pow_ne_pow c h hi).symm
      · exact T.pow_ne_pow c h hj
    rw [map_smul, LinearMap.smul_apply, ← pairing_def, T.S_two_orth' c hS j i hne, smul_zero]
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem W_W (c : ι) (hS : T.S c = 2) (b : ι) : T.W c (T.W c b) = b := by
  apply P.root.injective
  rw [T.root_W c hS (T.W c b)]
  have hs : ∑ i ∈ Finset.range (T.per c),
      P.pairing (T.W c b) ((T.σ ^ i) c) • P.root ((T.σ ^ i) c) =
      -∑ i ∈ Finset.range (T.per c), P.pairing b ((T.σ ^ i) c) • P.root ((T.σ ^ i) c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [T.pairing_W_orbit c hS b (Finset.mem_range.mp hi), neg_smul]
  rw [hs, T.root_W c hS]
  abel

theorem per_W (c : ι) (hS : T.S c = 2) (b : ι) : T.per (T.W c b) = T.per b := by
  have key : ∀ n, (T.σ ^ n) (T.W c b) = T.W c b ↔ (T.σ ^ n) b = b := by
    intro n
    rw [T.W_pow c hS]
    exact (T.W c).injective.eq_iff
  apply Nat.dvd_antisymm
  · exact (T.pow_eq_self_iff _ _).mp ((key _).mpr (T.pow_per b))
  · exact (T.pow_eq_self_iff _ _).mp ((key _).mp (T.pow_per _))

theorem S_W (c : ι) (hS : T.S c = 2) (b : ι) : T.S (T.W c b) = T.S b := by
  rw [T.S_eq, T.S_eq, T.per_W c hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.W_pow c hS, T.pairing_W]

theorem N_W (c : ι) (hS : T.S c = 2) (b : ι) :
    T.N (T.W c b) = T.N b - P.toLinearMap (T.N b) (P.coroot c) • T.N c := by
  have h0 : T.N (T.W c b) = ∑ j ∈ Finset.range (T.per b), P.root (T.W c ((T.σ ^ j) b)) := by
    unfold N
    rw [T.per_W c hS]
    simp_rw [T.W_pow c hS]
  have h1 : ∀ i, ∑ j ∈ Finset.range (T.per b), P.pairing ((T.σ ^ j) b) ((T.σ ^ i) c) =
      P.toLinearMap (T.N b) (P.coroot c) := by
    intro i
    rw [← T.pairing_fixed' i c (T.θ_N b)]
    unfold N
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [h0]
  simp_rw [T.root_W c hS]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h1]
  rw [← Finset.smul_sum]
  rfl

theorem Nc_W (c : ι) (hS : T.S c = 2) (b : ι) :
    T.Nc (T.W c b) = T.Nc b - P.toLinearMap (P.root c) (T.Nc b) • T.Nc c :=
  T.flip.N_W c (by rw [T.flip_S]; exact hS) b

theorem W_c (c : ι) (hS : T.S c = 2) (b : ι) (hb : T.S b = 1) :
    T.W c (T.c b) = T.c (T.W c b) := by
  have hb' : T.S (T.W c b) = 1 := by rw [T.S_W c hS, hb]
  apply P.root.injective
  rw [T.root_c _ hb', T.per_W c hS, T.W_pow c hS, T.root_W c hS, T.root_W c hS,
    T.root_W c hS, T.root_c b hb]
  have hp : ∀ i, P.pairing (T.c b) ((T.σ ^ i) c) =
      P.pairing b ((T.σ ^ i) c) + P.pairing ((T.σ ^ (T.per b / 2)) b) ((T.σ ^ i) c) := by
    intro i
    rw [pairing_def, T.root_c b hb, map_add, LinearMap.add_apply, ← pairing_def, ← pairing_def]
  simp_rw [hp, add_smul, Finset.sum_add_distrib]
  abel

end Twist

end Langlands.Stabilization.TwistedElliptic.RootOrbit
