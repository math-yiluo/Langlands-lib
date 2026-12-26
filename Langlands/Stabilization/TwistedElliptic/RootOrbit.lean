import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Orbits of an automorphism of a root datum preserving a positive system -/

noncomputable section

open Function

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit

set_option autoImplicit false

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- An automorphism of a root datum, given on indices and on both lattices, which preserves
the positive system cut out by a regular cocharacter `ν`. -/
structure Twist (P : RootDatum ι X Y) where
  σ : ι ≃ ι
  θ : X ≃ₗ[ℤ] X
  θ' : Y ≃ₗ[ℤ] Y
  root_σ : ∀ i, P.root (σ i) = θ (P.root i)
  coroot_σ : ∀ i, P.coroot (σ i) = θ' (P.coroot i)
  pairing_θ : ∀ x y, P.toLinearMap (θ x) (θ' y) = P.toLinearMap x y
  ν : Y
  ν_ne : ∀ i, P.toLinearMap (P.root i) ν ≠ 0
  ν_σ : ∀ i, 0 < P.toLinearMap (P.root (σ i)) ν ↔ 0 < P.toLinearMap (P.root i) ν

namespace Twist

variable {P : RootDatum ι X Y} (T : Twist P)

theorem root_pow (n : ℕ) (i : ι) : P.root ((T.σ ^ n) i) = (T.θ ^ n) (P.root i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, T.root_σ, ih, pow_succ', LinearEquiv.mul_apply]

theorem coroot_pow (n : ℕ) (i : ι) : P.coroot ((T.σ ^ n) i) = (T.θ' ^ n) (P.coroot i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, T.coroot_σ, ih, pow_succ', LinearEquiv.mul_apply]

theorem pairing_pow (n : ℕ) (x : X) (y : Y) :
    P.toLinearMap ((T.θ ^ n) x) ((T.θ' ^ n) y) = P.toLinearMap x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, pow_succ', LinearEquiv.mul_apply,
      T.pairing_θ, ih]

theorem pairing_σ (n : ℕ) (i j : ι) :
    P.pairing ((T.σ ^ n) i) ((T.σ ^ n) j) = P.pairing i j := by
  simp only [RootPairing.pairing, RootPairing.root', T.root_pow, T.coroot_pow]
  exact T.pairing_pow n _ _

theorem pos_iff_pow (n : ℕ) (i : ι) :
    0 < P.toLinearMap (P.root ((T.σ ^ n) i)) T.ν ↔ 0 < P.toLinearMap (P.root i) T.ν := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, T.ν_σ, ih]

/-- A finite sum along the orbit of a root is not zero: all its values on `ν` have one sign. -/
theorem sum_ne_zero (i : ι) {L : ℕ} (hL : 0 < L) :
    ∑ j ∈ Finset.range L, P.root ((T.σ ^ j) i) ≠ 0 := by
  intro h
  have h0 : ∑ j ∈ Finset.range L, P.toLinearMap (P.root ((T.σ ^ j) i)) T.ν = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum, h, map_zero, LinearMap.zero_apply]
  rcases lt_or_gt_of_ne (T.ν_ne i) with hi | hi
  · have : ∑ j ∈ Finset.range L, P.toLinearMap (P.root ((T.σ ^ j) i)) T.ν < 0 := by
      apply Finset.sum_neg
      · intro j _
        rcases lt_or_gt_of_ne (T.ν_ne ((T.σ ^ j) i)) with h1 | h1
        · exact h1
        · exact absurd ((T.pos_iff_pow j i).mp h1) (not_lt.mpr hi.le)
      · exact ⟨0, by simp [hL]⟩
    rw [h0] at this
    exact lt_irrefl _ this
  · have : 0 < ∑ j ∈ Finset.range L, P.toLinearMap (P.root ((T.σ ^ j) i)) T.ν := by
      apply Finset.sum_pos
      · intro j _
        exact (T.pos_iff_pow j i).mpr hi
      · exact ⟨0, by simp [hL]⟩
    rw [h0] at this
    exact lt_irrefl _ this

/-- A sum over `range n` is invariant under shifting by one when the endpoints agree. -/
theorem _root_.Langlands.Stabilization.TwistedElliptic.RootOrbit.sum_range_shift_one
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (h : f n = f 0) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ j ∈ Finset.range n, f j := by
  cases n with
  | zero => rfl
  | succ n => rw [Finset.sum_range_succ (fun j => f (j + 1)), Finset.sum_range_succ' f, h]

variable [Fintype ι]

/-- The orbit length of an index. -/
def per (a : ι) : ℕ := minimalPeriod T.σ a

theorem per_pos (a : ι) : 0 < T.per a := by
  have : IsPeriodicPt T.σ (orderOf T.σ) a := by
    change T.σ^[orderOf T.σ] a = a
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id]
  exact this.minimalPeriod_pos (orderOf_pos T.σ)

omit [Fintype ι] in
theorem pow_per (a : ι) : (T.σ ^ T.per a) a = a := by
  rw [Equiv.Perm.coe_pow]
  exact iterate_minimalPeriod

omit [Fintype ι] in
theorem pow_mul_per (a : ι) (m : ℕ) : (T.σ ^ (m * T.per a)) a = a := by
  induction m with
  | zero => simp
  | succ m ih => rw [add_mul, one_mul, pow_add, Equiv.Perm.mul_apply, T.pow_per, ih]

omit [Fintype ι] in
theorem pow_eq_self_iff (a : ι) (n : ℕ) : (T.σ ^ n) a = a ↔ T.per a ∣ n := by
  rw [Equiv.Perm.coe_pow]
  exact isPeriodicPt_iff_minimalPeriod_dvd

omit [Fintype ι] in
theorem pow_mod (a : ι) (n : ℕ) : (T.σ ^ (n % T.per a)) a = (T.σ ^ n) a := by
  conv_rhs => rw [← Nat.mod_add_div n (T.per a), pow_add, Equiv.Perm.mul_apply, mul_comm,
    T.pow_mul_per]

theorem per_pow (a : ι) (n : ℕ) : T.per ((T.σ ^ n) a) = T.per a := by
  unfold per
  rw [Equiv.Perm.coe_pow]
  have hp : IsPeriodicPt T.σ (T.per a) a := by
    have := T.pow_per a
    rw [Equiv.Perm.coe_pow] at this
    exact this
  exact minimalPeriod_apply_iterate (mk_mem_periodicPts (T.per_pos a) hp) n

omit [Fintype ι] in
/-- Shifting a sum over a whole number of periods. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] (g : ι → M) (a : ι) (k m : ℕ) :
    ∑ j ∈ Finset.range (m * T.per a), g ((T.σ ^ (j + k)) a) =
      ∑ j ∈ Finset.range (m * T.per a), g ((T.σ ^ j) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have e : (T.σ ^ (m * T.per a + k)) a = (T.σ ^ (0 + k)) a := by
      rw [zero_add, add_comm, pow_add, Equiv.Perm.mul_apply, T.pow_mul_per]
    have h := sum_range_shift_one (fun j => g ((T.σ ^ (j + k)) a)) (m * T.per a)
      (by simp only [e])
    simp only [add_assoc, add_comm 1 k] at h
    exact h

omit [Fintype ι] in
theorem sum_mul_per {M : Type*} [AddCommMonoid M] (g : ι → M) (a : ι) (m : ℕ) :
    ∑ j ∈ Finset.range (m * T.per a), g ((T.σ ^ j) a) =
      m • ∑ j ∈ Finset.range (T.per a), g ((T.σ ^ j) a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm, pow_add, Equiv.Perm.mul_apply, T.pow_mul_per]

omit [Fintype ι] in
theorem sum_shift' {M : Type*} [AddCommMonoid M] (g : ι → M) (a : ι) (k : ℕ) :
    ∑ j ∈ Finset.range (T.per a), g ((T.σ ^ (j + k)) a) =
      ∑ j ∈ Finset.range (T.per a), g ((T.σ ^ j) a) := by
  simpa using T.sum_shift g a k 1

/-- The orbit sum of a root. -/
def N (a : ι) : X := ∑ j ∈ Finset.range (T.per a), P.root ((T.σ ^ j) a)

/-- The orbit sum of a coroot. -/
def Nc (a : ι) : Y := ∑ j ∈ Finset.range (T.per a), P.coroot ((T.σ ^ j) a)

/-- The sum of the pairings of a root with the coroots of its orbit. -/
def S (a : ι) : ℤ := P.toLinearMap (P.root a) (T.Nc a)

omit [Fintype ι] in
theorem θ_N (a : ι) : T.θ (T.N a) = T.N a := by
  unfold N
  rw [map_sum]
  simp_rw [← T.root_σ, ← Equiv.Perm.mul_apply, ← pow_succ']
  exact T.sum_shift' (fun i => P.root i) a 1

omit [Fintype ι] in
theorem θ'_Nc (a : ι) : T.θ' (T.Nc a) = T.Nc a := by
  unfold Nc
  rw [map_sum]
  simp_rw [← T.coroot_σ, ← Equiv.Perm.mul_apply, ← pow_succ']
  exact T.sum_shift' (fun i => P.coroot i) a 1

theorem N_pow (a : ι) (n : ℕ) : T.N ((T.σ ^ n) a) = T.N a := by
  unfold N
  rw [T.per_pow]
  simp_rw [← Equiv.Perm.mul_apply, ← pow_add]
  exact T.sum_shift' (fun i => P.root i) a n

theorem Nc_pow (a : ι) (n : ℕ) : T.Nc ((T.σ ^ n) a) = T.Nc a := by
  unfold Nc
  rw [T.per_pow]
  simp_rw [← Equiv.Perm.mul_apply, ← pow_add]
  exact T.sum_shift' (fun i => P.coroot i) a n

theorem N_ne_zero (a : ι) : T.N a ≠ 0 := T.sum_ne_zero a (T.per_pos a)

omit [Fintype ι] in
/-- Pairing against a `θ'`-fixed vector is constant along orbits. -/
theorem pairing_fixed (n : ℕ) (i : ι) {y : Y} (hy : T.θ' y = y) :
    P.toLinearMap (P.root ((T.σ ^ n) i)) y = P.toLinearMap (P.root i) y := by
  have hy' : (T.θ' ^ n) y = y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hy]
  rw [T.root_pow, ← T.pairing_pow n (P.root i) y, hy']

omit [Fintype ι] in
theorem pairing_fixed' (n : ℕ) (i : ι) {x : X} (hx : T.θ x = x) :
    P.toLinearMap x (P.coroot ((T.σ ^ n) i)) = P.toLinearMap x (P.coroot i) := by
  have hx' : (T.θ ^ n) x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hx]
  rw [T.coroot_pow, ← T.pairing_pow n x (P.coroot i), hx']

theorem S_pow (a : ι) (n : ℕ) : T.S ((T.σ ^ n) a) = T.S a := by
  unfold S
  rw [T.Nc_pow, T.pairing_fixed n a (T.θ'_Nc a)]

omit [Fintype ι] in
theorem pairingIn_int (i j : ι) : P.pairingIn ℤ i j = P.pairing i j := by
  simpa using P.algebraMap_pairingIn ℤ i j

omit [Fintype ι] in
theorem pow_ne_self {a : ι} {i : ℕ} (h0 : 0 < i) (hi : i < T.per a) : (T.σ ^ i) a ≠ a := by
  rw [Ne, T.pow_eq_self_iff]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (not_le.mpr hi)

/-- No root is the difference of two roots of one orbit. -/
theorem root_ne_sub (a : ι) (m l : ℕ) (g : ι) :
    P.root g ≠ P.root ((T.σ ^ m) a) - P.root ((T.σ ^ l) a) := by
  intro hg
  apply T.sum_ne_zero g (T.per_pos a)
  have h : ∀ j, P.root ((T.σ ^ j) g) =
      P.root ((T.σ ^ (j + m)) a) - P.root ((T.σ ^ (j + l)) a) := by
    intro j
    rw [T.root_pow, hg, map_sub, ← T.root_pow, ← T.root_pow, pow_add, pow_add,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hm : ∑ j ∈ Finset.range (T.per a), P.root ((T.σ ^ (j + m)) a) = T.N a :=
    T.sum_shift' (fun i => P.root i) a m
  have hl : ∑ j ∈ Finset.range (T.per a), P.root ((T.σ ^ (j + l)) a) = T.N a :=
    T.sum_shift' (fun i => P.root i) a l
  simp_rw [h, Finset.sum_sub_distrib]
  rw [hm, hl, sub_self]

/-- Distinct roots of one orbit have nonpositive pairing. -/
theorem pairing_nonpos (a : ι) (n : ℕ) (h : (T.σ ^ n) a ≠ a) :
    P.pairing a ((T.σ ^ n) a) ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨g, hg⟩ := P.root_sub_root_mem_of_pairingIn_pos
    (by rwa [pairingIn_int]) (Ne.symm h)
  exact T.root_ne_sub a 0 n g (by simpa using hg)

omit [Fintype ι] in
theorem S_eq (a : ι) :
    T.S a = ∑ i ∈ Finset.range (T.per a), P.pairing a ((T.σ ^ i) a) := by
  unfold S Nc
  rw [map_sum]
  rfl

theorem S_le_two (a : ι) : T.S a ≤ 2 := by
  rw [T.S_eq]
  obtain ⟨n, hn⟩ : ∃ n, T.per a = n + 1 := ⟨T.per a - 1, by have := T.per_pos a; omega⟩
  rw [hn, Finset.sum_range_succ']
  simp only [pow_zero, Equiv.Perm.one_apply, RootPairing.pairing_same]
  have : ∑ i ∈ Finset.range n, P.pairing a ((T.σ ^ (i + 1)) a) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply T.pairing_nonpos
    apply T.pow_ne_self (Nat.succ_pos i)
    rw [Finset.mem_range] at hi
    omega
  linarith

theorem rootForm_θ (x y : X) : P.RootForm (T.θ x) (T.θ y) = P.RootForm x y := by
  simp only [RootPairing.rootForm_apply_apply]
  rw [← Equiv.sum_comp T.σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  change P.toLinearMap (T.θ x) (P.coroot (T.σ k)) * P.toLinearMap (T.θ y) (P.coroot (T.σ k)) =
    P.toLinearMap x (P.coroot k) * P.toLinearMap y (P.coroot k)
  rw [T.coroot_σ, T.pairing_θ, T.pairing_θ]

theorem rootForm_pow (n : ℕ) (x y : X) :
    P.RootForm ((T.θ ^ n) x) ((T.θ ^ n) y) = P.RootForm x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, T.rootForm_θ, ih]

omit [Fintype ι] in
theorem θ_pow_N (a : ι) (n : ℕ) : (T.θ ^ n) (T.N a) = T.N a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, T.θ_N]

omit [Fintype ι] in
theorem θ'_pow_Nc (a : ι) (n : ℕ) : (T.θ' ^ n) (T.Nc a) = T.Nc a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, T.θ'_Nc]

theorem rootForm_comm (x y : X) : P.RootForm x y = P.RootForm y x := by
  simp only [RootPairing.rootForm_apply_apply, mul_comm]

/-- The basic identity `⟨x, α^∨⟩ (α, α) = 2 (x, α)` for the canonical form. -/
theorem pairing_mul_rootForm (x : X) (i : ι) :
    P.toLinearMap x (P.coroot i) * P.RootForm (P.root i) (P.root i) =
      2 * P.RootForm x (P.root i) := by
  have h := congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot i)
  rw [map_smul, map_nsmul, RootPairing.toLinearMap_apply_apply_Polarization, smul_eq_mul,
    nsmul_eq_mul] at h
  rw [mul_comm, h, rootForm_comm (P := P)]
  norm_num

theorem rootForm_root_pos (i : ι) : 0 < P.RootForm (P.root i) (P.root i) :=
  P.rootForm_pos_of_ne_zero (Submodule.subset_span ⟨i, rfl⟩) (P.ne_zero i)

omit [Fintype ι] in
theorem N_mem (a : ι) : T.N a ∈ P.rootSpan ℤ :=
  Submodule.sum_mem _ fun _ _ => Submodule.subset_span ⟨_, rfl⟩

theorem rootForm_N_N (a : ι) :
    P.RootForm (T.N a) (T.N a) = (T.per a : ℤ) * P.RootForm (P.root a) (T.N a) := by
  have h : ∀ i, P.RootForm (P.root ((T.σ ^ i) a)) (T.N a) =
      P.RootForm (P.root a) (T.N a) := by
    intro i
    rw [T.root_pow]
    conv_lhs => rw [← T.θ_pow_N a i]
    rw [T.rootForm_pow]
  have hs : P.RootForm (T.N a) =
      ∑ i ∈ Finset.range (T.per a), P.RootForm (P.root ((T.σ ^ i) a)) := map_sum _ _ _
  rw [hs, LinearMap.sum_apply]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem rootForm_root_N_pos (a : ι) : 0 < P.RootForm (P.root a) (T.N a) := by
  have h1 := P.rootForm_pos_of_ne_zero (T.N_mem a) (T.N_ne_zero a)
  rw [T.rootForm_N_N] at h1
  have hp : (0 : ℤ) < T.per a := by exact_mod_cast T.per_pos a
  by_contra h
  rw [not_lt] at h
  nlinarith

theorem S_mul (a : ι) :
    T.S a * P.RootForm (P.root a) (P.root a) = 2 * P.RootForm (P.root a) (T.N a) := by
  have hB : ∀ i, P.RootForm (P.root a) (P.root a) =
      P.RootForm (P.root ((T.σ ^ i) a)) (P.root ((T.σ ^ i) a)) := by
    intro i
    rw [T.root_pow, T.rootForm_pow]
  have hs : P.RootForm (P.root a) (T.N a) =
      ∑ i ∈ Finset.range (T.per a), P.RootForm (P.root a) (P.root ((T.σ ^ i) a)) :=
    map_sum _ _ _
  rw [T.S_eq, Finset.sum_mul, hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB i]
  exact pairing_mul_rootForm (P.root a) ((T.σ ^ i) a)

theorem S_pos (a : ι) : 0 < T.S a := by
  have h1 := T.S_mul a
  have h2 := T.rootForm_root_N_pos a
  have h3 := rootForm_root_pos (P := P) a
  nlinarith

theorem S_one_or_two (a : ι) : T.S a = 1 ∨ T.S a = 2 := by
  have := T.S_pos a
  have := T.S_le_two a
  omega

omit [Fintype ι] in
/-- Comparing the pairing of an orbit sum with a coroot and of a root with a coroot orbit sum. -/
theorem per_mul_pairing_N (a e : ι) :
    (T.per e : ℤ) * P.toLinearMap (T.N a) (P.coroot e) =
      T.per a * P.toLinearMap (P.root a) (T.Nc e) := by
  have hMa : (T.σ ^ (T.per e * T.per a)) a = a := T.pow_mul_per a _
  have hMe : (T.σ ^ (T.per e * T.per a)) e = e := by
    rw [mul_comm]; exact T.pow_mul_per e _
  have h1 : ∑ i ∈ Finset.range (T.per e * T.per a), P.pairing ((T.σ ^ i) a) e =
      (T.per e) • ∑ i ∈ Finset.range (T.per a), P.pairing ((T.σ ^ i) a) e :=
    T.sum_mul_per (fun i => P.pairing i e) a (T.per e)
  have h2 : ∑ i ∈ Finset.range (T.per a * T.per e), P.pairing a ((T.σ ^ i) e) =
      (T.per a) • ∑ i ∈ Finset.range (T.per e), P.pairing a ((T.σ ^ i) e) :=
    T.sum_mul_per (fun i => P.pairing a i) e (T.per a)
  have hN : P.toLinearMap (T.N a) (P.coroot e) =
      ∑ i ∈ Finset.range (T.per a), P.pairing ((T.σ ^ i) a) e := by
    unfold N
    rw [map_sum, LinearMap.sum_apply]
    rfl
  have hNc : P.toLinearMap (P.root a) (T.Nc e) =
      ∑ i ∈ Finset.range (T.per e), P.pairing a ((T.σ ^ i) e) := by
    unfold Nc
    rw [map_sum]
    rfl
  rw [hN, hNc, ← nsmul_eq_mul, ← nsmul_eq_mul, ← h1, ← h2, mul_comm (T.per a)]
  set M := T.per e * T.per a with hM
  have h3 : ∀ i ∈ Finset.range M, P.pairing ((T.σ ^ i) a) e =
      P.pairing a ((T.σ ^ (M - 1 - i + 1)) e) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show M - 1 - i + 1 = M - i by omega, ← T.pairing_σ (M - i) ((T.σ ^ i) a) e,
      ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hi.le, hMa]
  rw [Finset.sum_congr rfl h3]
  have h4 : ∑ j ∈ Finset.range M, P.pairing a ((T.σ ^ (M - 1 - j + 1)) e) =
      ∑ j ∈ Finset.range M, P.pairing a ((T.σ ^ (j + 1)) e) :=
    Finset.sum_range_reflect (fun j => P.pairing a ((T.σ ^ (j + 1)) e)) M
  rw [h4]
  exact sum_range_shift_one (fun i => P.pairing a ((T.σ ^ i) e)) M
    (by show P.pairing a ((T.σ ^ M) e) = P.pairing a ((T.σ ^ 0) e); rw [hMe]; rfl)

/-- If the pairings with all coroot orbit sums are proportional, so are the orbit sums. -/
theorem smul_N_eq_of_forall (a b : ι) (p q : ℤ)
    (h : ∀ e, p * P.toLinearMap (P.root a) (T.Nc e) = q * P.toLinearMap (P.root b) (T.Nc e)) :
    (p * T.per b) • T.N a = (q * T.per a) • T.N b := by
  rw [← sub_eq_zero]
  apply P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
  · exact sub_mem (Submodule.smul_mem _ _ (T.N_mem a)) (Submodule.smul_mem _ _ (T.N_mem b))
  · have hz : ∀ e, P.toLinearMap ((p * T.per b) • T.N a - (q * T.per a) • T.N b)
        (P.coroot e) = 0 := by
      intro e
      have h1 := T.per_mul_pairing_N a e
      have h2 := T.per_mul_pairing_N b e
      have h3 := h e
      have hpe : (0 : ℤ) < T.per e := by exact_mod_cast T.per_pos e
      rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      apply mul_left_cancel₀ hpe.ne'
      linear_combination (p * T.per b) * h1 - (q * T.per a) * h2 + (T.per a * T.per b : ℤ) * h3
    rw [RootPairing.rootForm_apply_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    change P.toLinearMap _ (P.coroot e) * P.toLinearMap _ (P.coroot e) = 0
    rw [hz e, zero_mul]

theorem rootForm_N_root_pos (b : ι) : 0 < P.RootForm (T.N b) (P.root b) := by
  rw [rootForm_comm (P := P)]
  exact T.rootForm_root_N_pos b

theorem exists_pairing_pos (a b : ι) (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ e, p * P.toLinearMap (P.root a) (T.Nc e) = q * P.toLinearMap (P.root b) (T.Nc e)) :
    ∃ i, 0 < P.pairing ((T.σ ^ i) a) b := by
  have hz := T.smul_N_eq_of_forall a b p q h
  have h1 := congrArg (fun x => P.RootForm x (P.root b)) hz
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 := T.rootForm_N_root_pos b
  have hpa : (0 : ℤ) < T.per a := by exact_mod_cast T.per_pos a
  have hpb : (0 : ℤ) < T.per b := by exact_mod_cast T.per_pos b
  have h3 : 0 < P.RootForm (T.N a) (P.root b) := by
    by_contra h4
    rw [not_lt] at h4
    have h5 : 0 < q * T.per a * P.RootForm (T.N b) (P.root b) := by positivity
    have h6 : p * T.per b * P.RootForm (T.N a) (P.root b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
    linarith
  have hs : P.RootForm (T.N a) =
      ∑ i ∈ Finset.range (T.per a), P.RootForm (P.root ((T.σ ^ i) a)) := map_sum _ _ _
  rw [hs, LinearMap.sum_apply] at h3
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have : ∑ i ∈ Finset.range (T.per a), P.RootForm (P.root ((T.σ ^ i) a)) (P.root b) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have k := pairing_mul_rootForm (P := P) (P.root ((T.σ ^ i) a)) b
    have hb := rootForm_root_pos (P := P) b
    have hi := hne i
    change P.pairing ((T.σ ^ i) a) b * _ = _ at k
    nlinarith
  linarith

/-- Equal pairings with all coroot orbit sums force equal orbits. -/
theorem orbit_of_forall_eq (a b : ι)
    (h : ∀ e, P.toLinearMap (P.root a) (T.Nc e) = P.toLinearMap (P.root b) (T.Nc e)) :
    ∃ n, (T.σ ^ n) a = b := by
  have h' : ∀ e, (1 : ℤ) * P.toLinearMap (P.root a) (T.Nc e) =
      1 * P.toLinearMap (P.root b) (T.Nc e) := by
    intro e; rw [h e]
  obtain ⟨i, hi⟩ := T.exists_pairing_pos a b 1 1 one_pos one_pos h'
  by_cases hab : (T.σ ^ i) a = b
  · exact ⟨i, hab⟩
  exfalso
  obtain ⟨g, hg⟩ := P.root_sub_root_mem_of_pairingIn_pos (by rwa [pairingIn_int]) hab
  have hz := T.smul_N_eq_of_forall a b 1 1 h'
  simp only [one_mul, natCast_zsmul] at hz
  apply T.sum_ne_zero g (L := T.per b * T.per a) (Nat.mul_pos (T.per_pos b) (T.per_pos a))
  have e1 : ∀ j, P.root ((T.σ ^ j) g) =
      P.root ((T.σ ^ (j + i)) a) - P.root ((T.σ ^ j) b) := by
    intro j
    rw [T.root_pow, hg, map_sub, ← T.root_pow, ← T.root_pow, pow_add, Equiv.Perm.mul_apply]
  have s1 : ∑ j ∈ Finset.range (T.per b * T.per a), P.root ((T.σ ^ (j + i)) a) =
      ∑ j ∈ Finset.range (T.per b * T.per a), P.root ((T.σ ^ j) a) :=
    T.sum_shift (fun x => P.root x) a i (T.per b)
  have s2 : ∑ j ∈ Finset.range (T.per b * T.per a), P.root ((T.σ ^ j) a) = T.per b • T.N a :=
    T.sum_mul_per (fun x => P.root x) a (T.per b)
  have s3 : ∑ j ∈ Finset.range (T.per b * T.per a), P.root ((T.σ ^ j) b) = T.per a • T.N b := by
    rw [mul_comm]; exact T.sum_mul_per (fun x => P.root x) b (T.per a)
  simp_rw [e1, Finset.sum_sub_distrib]
  rw [s1, s2, s3, hz, sub_self]

theorem S_two_orth (a : ι) (hS : T.S a = 2) (j : ℕ) (h0 : 0 < j) (hj : j < T.per a) :
    P.pairing a ((T.σ ^ j) a) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, T.per a = n + 1 := ⟨T.per a - 1, by have := T.per_pos a; omega⟩
  have hsum : ∑ i ∈ Finset.range n, P.pairing a ((T.σ ^ (i + 1)) a) = 0 := by
    have := T.S_eq a
    rw [hS, hn, Finset.sum_range_succ'] at this
    simp only [pow_zero, Equiv.Perm.one_apply, RootPairing.pairing_same] at this
    linarith
  have hnp : ∀ i ∈ Finset.range n, P.pairing a ((T.σ ^ (i + 1)) a) ≤ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact T.pairing_nonpos a _ (T.pow_ne_self (Nat.succ_pos i) (by omega))
  have := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hsum (j - 1)
    (by rw [Finset.mem_range]; omega)
  rwa [Nat.sub_add_cancel h0] at this

/-- For `S a = 1` the orbit of `a` contains exactly one root with negative pairing, at half
the period. -/
theorem S_one_structure (a : ι) (hS : T.S a = 1) :
    T.per a = 2 * (T.per a / 2) ∧ 0 < T.per a / 2 ∧
      P.pairing a ((T.σ ^ (T.per a / 2)) a) = -1 ∧
      ∀ i, 0 < i → i < T.per a → i ≠ T.per a / 2 → P.pairing a ((T.σ ^ i) a) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, T.per a = n + 1 := ⟨T.per a - 1, by have := T.per_pos a; omega⟩
  have hsum : ∑ i ∈ Finset.range n, P.pairing a ((T.σ ^ (i + 1)) a) = -1 := by
    have := T.S_eq a
    rw [hS, hn, Finset.sum_range_succ'] at this
    simp only [pow_zero, Equiv.Perm.one_apply, RootPairing.pairing_same] at this
    linarith
  have hnp : ∀ i ∈ Finset.range n, P.pairing a ((T.σ ^ (i + 1)) a) ≤ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact T.pairing_nonpos a _ (T.pow_ne_self (Nat.succ_pos i) (by omega))
  obtain ⟨k0, hk0, hneg⟩ : ∃ k0 ∈ Finset.range n, P.pairing a ((T.σ ^ (k0 + 1)) a) < 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    have : ∑ i ∈ Finset.range n, P.pairing a ((T.σ ^ (i + 1)) a) = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hnp i hi) (hc i hi)
    linarith
  have hsplit := Finset.add_sum_erase (Finset.range n)
    (fun i => P.pairing a ((T.σ ^ (i + 1)) a)) hk0
  have hrest : ∑ i ∈ (Finset.range n).erase k0, P.pairing a ((T.σ ^ (i + 1)) a) ≤ 0 :=
    Finset.sum_nonpos fun i hi => hnp i (Finset.mem_of_mem_erase hi)
  have hk : P.pairing a ((T.σ ^ (k0 + 1)) a) = -1 := by linarith
  have hzero : ∀ i ∈ (Finset.range n).erase k0, P.pairing a ((T.σ ^ (i + 1)) a) = 0 := by
    have h0 : ∑ i ∈ (Finset.range n).erase k0, P.pairing a ((T.σ ^ (i + 1)) a) = 0 := by
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonpos
      fun i hi => hnp i (Finset.mem_of_mem_erase hi)).mp h0
  rw [Finset.mem_range] at hk0
  have hk' : P.pairing a ((T.σ ^ (T.per a - (k0 + 1))) a) < 0 := by
    have e1 : P.pairing a ((T.σ ^ (T.per a - (k0 + 1))) a) =
        P.pairing ((T.σ ^ (k0 + 1)) a) a := by
      rw [← T.pairing_σ (k0 + 1) a, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.add_sub_cancel' (by omega), T.pow_per]
    rw [e1, ← pairingIn_int, P.pairingIn_lt_zero_iff ℤ, pairingIn_int]
    exact hneg
  have hper : T.per a = 2 * (k0 + 1) := by
    by_contra hne
    have h0 := hzero (T.per a - (k0 + 1) - 1)
      (by rw [Finset.mem_erase, Finset.mem_range]; constructor <;> omega)
    rw [show T.per a - (k0 + 1) - 1 + 1 = T.per a - (k0 + 1) by omega] at h0
    linarith
  have hhalf : T.per a / 2 = k0 + 1 := by omega
  refine ⟨by omega, by omega, by rw [hhalf]; exact hk, fun i hi0 hi hik => ?_⟩
  have := hzero (i - 1) (by rw [Finset.mem_erase, Finset.mem_range]; constructor <;> omega)
  rwa [Nat.sub_add_cancel hi0] at this

omit [Fintype ι] in
theorem pairing_def (i j : ι) : P.pairing i j = P.toLinearMap (P.root i) (P.coroot j) := rfl

/-- Distinct roots of one orbit have nonpositive pairing, in either order. -/
theorem pairing_nonpos_pow (a : ι) (m n : ℕ) (h : (T.σ ^ m) a ≠ (T.σ ^ n) a) :
    P.pairing ((T.σ ^ m) a) ((T.σ ^ n) a) ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨g, hg⟩ := P.root_sub_root_mem_of_pairingIn_pos (by rwa [pairingIn_int]) h
  exact T.root_ne_sub a m n g hg

theorem pairing_nonpos_self (a : ι) (m : ℕ) (h : (T.σ ^ m) a ≠ a) :
    P.pairing ((T.σ ^ m) a) a ≤ 0 := by
  have := T.pairing_nonpos_pow a m 0 (by rwa [pow_zero, Equiv.Perm.one_apply])
  rwa [pow_zero, Equiv.Perm.one_apply] at this

theorem pairing_half_symm (a : ι) (hS : T.S a = 1) :
    P.pairing ((T.σ ^ (T.per a / 2)) a) a = -1 := by
  obtain ⟨hper, -, hm, -⟩ := T.S_one_structure a hS
  have := T.pairing_σ (T.per a / 2) a ((T.σ ^ (T.per a / 2)) a)
  rw [← Equiv.Perm.mul_apply, ← pow_add, show T.per a / 2 + T.per a / 2 = T.per a by omega,
    T.pow_per] at this
  rw [this, hm]

theorem pow_pow_eq (a : ι) (m n : ℕ) :
    (T.σ ^ n) a = (T.σ ^ m) ((T.σ ^ (n + m * T.per a - m)) a) := by
  have hle : m ≤ m * T.per a := Nat.le_mul_of_pos_right _ (T.per_pos a)
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega : m ≤ n + m * T.per a),
    pow_add, Equiv.Perm.mul_apply, T.pow_mul_per]

/-- The pairing of two roots of one orbit, moved to the base point. -/
theorem pairing_pow_pow (a : ι) (m n : ℕ) :
    P.pairing ((T.σ ^ m) a) ((T.σ ^ n) a) =
      P.pairing a ((T.σ ^ (n + m * T.per a - m)) a) := by
  rw [T.pow_pow_eq a m n, T.pairing_σ]

/-- For `S a = 2` distinct roots of the orbit of `a` are orthogonal. -/
theorem S_two_orth' (a : ι) (hS : T.S a = 2) (m n : ℕ) (h : (T.σ ^ m) a ≠ (T.σ ^ n) a) :
    P.pairing ((T.σ ^ m) a) ((T.σ ^ n) a) = 0 := by
  rw [T.pairing_pow_pow, ← T.pow_mod a]
  have hd : (T.σ ^ (n + m * T.per a - m)) a ≠ a := by
    intro hd; apply h; rw [T.pow_pow_eq a m n, hd]
  apply T.S_two_orth a hS _ _ (Nat.mod_lt _ (T.per_pos a))
  rcases Nat.eq_zero_or_pos ((n + m * T.per a - m) % T.per a) with h0 | h0
  · exfalso; apply hd; rw [← T.pow_mod, h0, pow_zero, Equiv.Perm.one_apply]
  · exact h0

/-- For `S a = 1`, the index of the root `a + σ^{per a / 2} a`. -/
def c (a : ι) : ι := P.reflectionPerm ((T.σ ^ (T.per a / 2)) a) a

theorem root_c (a : ι) (hS : T.S a = 1) :
    P.root (T.c a) = P.root a + P.root ((T.σ ^ (T.per a / 2)) a) := by
  obtain ⟨-, -, hm, -⟩ := T.S_one_structure a hS
  rw [c, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, hm, neg_one_smul,
    sub_neg_eq_add]

theorem coroot_c (a : ι) (hS : T.S a = 1) :
    P.coroot (T.c a) = P.coroot a + P.coroot ((T.σ ^ (T.per a / 2)) a) := by
  rw [c, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
    T.pairing_half_symm a hS, neg_one_smul, sub_neg_eq_add]

theorem root_pow_c (a : ι) (hS : T.S a = 1) (n : ℕ) :
    P.root ((T.σ ^ n) (T.c a)) =
      P.root ((T.σ ^ n) a) + P.root ((T.σ ^ (n + T.per a / 2)) a) := by
  rw [T.root_pow n (T.c a), T.root_c a hS, map_add, ← T.root_pow n a, ← T.root_pow n,
    ← Equiv.Perm.mul_apply, ← pow_add]

theorem coroot_pow_c (a : ι) (hS : T.S a = 1) (n : ℕ) :
    P.coroot ((T.σ ^ n) (T.c a)) =
      P.coroot ((T.σ ^ n) a) + P.coroot ((T.σ ^ (n + T.per a / 2)) a) := by
  rw [T.coroot_pow n (T.c a), T.coroot_c a hS, map_add, ← T.coroot_pow n a, ← T.coroot_pow n,
    ← Equiv.Perm.mul_apply, ← pow_add]

theorem pow_half_c (a : ι) (hS : T.S a = 1) :
    (T.σ ^ (T.per a / 2)) (T.c a) = T.c a := by
  obtain ⟨hper, -, -, -⟩ := T.S_one_structure a hS
  apply P.root.injective
  rw [T.root_pow_c a hS, T.root_c a hS, show T.per a / 2 + T.per a / 2 = T.per a by omega,
    T.pow_per, add_comm]

theorem pairing_c_self (a : ι) (hS : T.S a = 1) : P.pairing (T.c a) a = 1 := by
  rw [pairing_def, T.root_c a hS, map_add, LinearMap.add_apply, ← pairing_def, ← pairing_def,
    RootPairing.pairing_same, T.pairing_half_symm a hS]
  norm_num

theorem per_c (a : ι) (hS : T.S a = 1) : T.per (T.c a) = T.per a / 2 := by
  obtain ⟨hper, hpos, -, -⟩ := T.S_one_structure a hS
  have hd : T.per (T.c a) ∣ T.per a / 2 := (T.pow_eq_self_iff _ _).mp (T.pow_half_c a hS)
  have hle := Nat.le_of_dvd hpos hd
  have hm0 := T.per_pos (T.c a)
  by_contra hne
  have hlt : T.per (T.c a) < T.per a / 2 := lt_of_le_of_ne hle hne
  have e : P.pairing ((T.σ ^ T.per (T.c a)) (T.c a)) a = P.pairing (T.c a) a := by
    rw [T.pow_per]
  rw [pairing_def ((T.σ ^ T.per (T.c a)) (T.c a)), T.root_pow_c a hS, map_add,
    LinearMap.add_apply, ← pairing_def, ← pairing_def, T.pairing_c_self a hS] at e
  have h1 := T.pairing_nonpos_self a (T.per (T.c a)) (T.pow_ne_self hm0 (by omega))
  have h2 := T.pairing_nonpos_self a (T.per (T.c a) + T.per a / 2)
    (T.pow_ne_self (by omega) (by omega))
  linarith

theorem N_c (a : ι) (hS : T.S a = 1) : T.N (T.c a) = T.N a := by
  obtain ⟨hper, -, -, -⟩ := T.S_one_structure a hS
  unfold N
  rw [T.per_c a hS]
  conv_rhs => rw [hper, two_mul, Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T.root_pow_c a hS, Nat.add_comm j]

theorem Nc_c (a : ι) (hS : T.S a = 1) : T.Nc (T.c a) = T.Nc a := by
  obtain ⟨hper, -, -, -⟩ := T.S_one_structure a hS
  unfold Nc
  rw [T.per_c a hS]
  conv_rhs => rw [hper, two_mul, Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T.coroot_pow_c a hS, Nat.add_comm j]

theorem S_c (a : ι) (hS : T.S a = 1) : T.S (T.c a) = 2 := by
  have h1 := hS
  have h2 := T.S_pow a (T.per a / 2)
  unfold S at h1 h2 ⊢
  rw [T.Nc_pow] at h2
  rw [T.Nc_c a hS, T.root_c a hS, map_add, LinearMap.add_apply, h2, h1]
  norm_num

theorem c_pow (a : ι) (hS : T.S a = 1) (i : ℕ) : T.c ((T.σ ^ i) a) = (T.σ ^ i) (T.c a) := by
  have hS' : T.S ((T.σ ^ i) a) = 1 := by rw [T.S_pow, hS]
  apply P.root.injective
  rw [T.root_pow_c a hS i, T.root_c _ hS', T.per_pow, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.add_comm (T.per a / 2) i]

omit [Fintype ι] in
theorem root_neg_self (a : ι) : P.root (P.reflectionPerm a a) = -P.root a := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

/-- Pairings with all coroot orbit sums in ratio `2 : 1` force `S a = 1` and put `b` in the
orbit of `c a`. -/
theorem orbit_of_forall_two [P.IsReduced] (a b : ι)
    (h : ∀ e, 2 * P.toLinearMap (P.root a) (T.Nc e) = P.toLinearMap (P.root b) (T.Nc e)) :
    T.S a = 1 ∧ ∃ n, (T.σ ^ n) (T.c a) = b := by
  have h' : ∀ e, (2 : ℤ) * P.toLinearMap (P.root a) (T.Nc e) =
      1 * P.toLinearMap (P.root b) (T.Nc e) := by
    intro e; rw [h e, one_mul]
  obtain ⟨i, hi⟩ := T.exists_pairing_pos a b 2 1 two_pos one_pos h'
  have hfix : ∀ (k : ℕ) e, P.toLinearMap (P.root ((T.σ ^ k) a)) (T.Nc e) =
      P.toLinearMap (P.root a) (T.Nc e) := fun k e => T.pairing_fixed k a (T.θ'_Nc e)
  have hxb : (T.σ ^ i) a ≠ b := by
    intro hx
    have h1 := h a
    rw [← hx, hfix] at h1
    have := T.S_pos a
    unfold S at this
    linarith
  obtain ⟨g, hg⟩ := P.root_sub_root_mem_of_pairingIn_pos (by rwa [pairingIn_int]) hxb
  have hg' : ∀ e, P.toLinearMap (P.root (P.reflectionPerm a a)) (T.Nc e) =
      P.toLinearMap (P.root g) (T.Nc e) := by
    intro e
    rw [root_neg_self, hg, map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply, hfix,
      ← h e]
    ring
  obtain ⟨n, hn⟩ := T.orbit_of_forall_eq _ _ hg'
  have hy : P.root b = P.root ((T.σ ^ i) a) + P.root ((T.σ ^ n) a) := by
    have := congrArg P.root hn
    rw [T.root_pow, root_neg_self, map_neg, ← T.root_pow, hg, eq_sub_iff_add_eq] at this
    rw [← this]
    abel
  have hS1 : T.S a = 1 := by
    rcases T.S_one_or_two a with h1 | h2
    · exact h1
    exfalso
    by_cases hxy : (T.σ ^ n) a = (T.σ ^ i) a
    · rw [hxy] at hy
      have hli : ¬ LinearIndependent ℤ ![P.root b, P.root ((T.σ ^ i) a)] := by
        rw [LinearIndependent.pair_iff]
        intro hcon
        have := hcon 1 (-2) (by rw [hy, one_smul, neg_smul, two_smul]; abel)
        norm_num at this
      rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) b ((T.σ ^ i) a) hli with h3 | h3
      · rw [hy] at h3
        have := congrArg (fun v => P.toLinearMap v (P.coroot ((T.σ ^ i) a))) h3
        simp only [map_add, LinearMap.add_apply, ← pairing_def, RootPairing.pairing_same] at this
        norm_num at this
      · rw [hy] at h3
        have := congrArg (fun v => P.toLinearMap v (P.coroot ((T.σ ^ i) a))) h3
        simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, ← pairing_def,
          RootPairing.pairing_same] at this
        norm_num at this
    · have h0 := T.S_two_orth' a h2 n i hxy
      apply T.root_ne_sub a n i (P.reflectionPerm ((T.σ ^ i) a) b)
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, pairing_def, hy,
        map_add, LinearMap.add_apply, ← pairing_def, ← pairing_def, h0, RootPairing.pairing_same,
        add_zero, two_smul]
      abel
  refine ⟨hS1, T.orbit_of_forall_eq _ _ fun e => ?_⟩
  rw [T.root_c a hS1, map_add, LinearMap.add_apply, hfix, ← h e]
  ring

/-- Proportional pairings with all coroot orbit sums: the three possible ratios. -/
theorem orbit_compare [P.IsReduced] (a b : ι) (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ e, p * P.toLinearMap (P.root a) (T.Nc e) = q * P.toLinearMap (P.root b) (T.Nc e)) :
    (p = q ∧ ∃ n, (T.σ ^ n) a = b) ∨ (p = 2 * q ∧ T.S a = 1 ∧ ∃ n, (T.σ ^ n) (T.c a) = b) ∨
      (q = 2 * p ∧ T.S b = 1 ∧ ∃ n, (T.σ ^ n) (T.c b) = a) := by
  have htri : p = q ∨ p = 2 * q ∨ q = 2 * p := by
    have ha : p * T.S a = q * P.toLinearMap (P.root b) (T.Nc a) := h a
    have hb : p * P.toLinearMap (P.root a) (T.Nc b) = q * T.S b := h b
    generalize P.toLinearMap (P.root b) (T.Nc a) = x at ha
    generalize P.toLinearMap (P.root a) (T.Nc b) = y at hb
    have hSa := T.S_pos a
    have hSb := T.S_pos b
    have hx : 0 < x := by nlinarith
    have hy : 0 < y := by nlinarith
    have hxy : x * y = T.S a * T.S b := by
      have hpq : p * q ≠ 0 := by positivity
      apply mul_left_cancel₀ hpq
      calc p * q * (x * y) = (q * x) * (p * y) := by ring
        _ = (p * T.S a) * (q * T.S b) := by rw [ha, hb]
        _ = p * q * (T.S a * T.S b) := by ring
    rcases T.S_one_or_two a with h1 | h1 <;> rcases T.S_one_or_two b with h2 | h2 <;>
      rw [h1, h2] at hxy <;> rw [h1] at ha <;>
      (have hx4 : x ≤ 4 := (by nlinarith); interval_cases x <;> omega)
  rcases htri with hpq | hpq | hpq
  · left
    refine ⟨hpq, T.orbit_of_forall_eq a b fun e => ?_⟩
    have := h e
    rw [hpq] at this
    exact mul_left_cancel₀ hq.ne' this
  · right; left
    have h2 : ∀ e, 2 * P.toLinearMap (P.root a) (T.Nc e) =
        P.toLinearMap (P.root b) (T.Nc e) := by
      intro e
      have := h e
      rw [hpq] at this
      apply mul_left_cancel₀ hq.ne'
      linarith
    exact ⟨hpq, T.orbit_of_forall_two a b h2⟩
  · right; right
    have h2 : ∀ e, 2 * P.toLinearMap (P.root b) (T.Nc e) =
        P.toLinearMap (P.root a) (T.Nc e) := by
      intro e
      have := h e
      rw [hpq] at this
      apply mul_left_cancel₀ hp.ne'
      linarith
    exact ⟨hpq, T.orbit_of_forall_two b a h2⟩

end Twist

end Langlands.Stabilization.TwistedElliptic.RootOrbit
