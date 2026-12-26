import Langlands.Stabilization.TwistedElliptic.RootOrbitWeyl

/-! # Root data built from orbit sums -/

noncomputable section

open Function

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit

set_option autoImplicit false

universe u

/-! ### Root data from a set of pairs -/

section Pairs

variable {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']

/-- The reflection of the pair `q` in the pair `p`. -/
def pairRefl (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) (p q : X' × Y') : X' × Y' :=
  (q.1 - B q.1 p.2 • p.1, q.2 - B p.1 q.2 • p.2)

theorem pairRefl_pairRefl (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) {p : X' × Y'} (hp : B p.1 p.2 = 2)
    (q : X' × Y') : pairRefl B p (pairRefl B p q) = q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only at hp
  simp only [pairRefl, Prod.mk.injEq, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hp]
  constructor
  · module
  · module

/-- The root datum whose roots and coroots are the two components of a set of pairs. -/
def ofPairs (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) [B.IsPerfPair] (R : Set (X' × Y'))
    (two : ∀ p ∈ R, B p.1 p.2 = 2) (refl : ∀ p ∈ R, ∀ q ∈ R, pairRefl B p q ∈ R)
    (inj₁ : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p = q)
    (inj₂ : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p = q) : RootDatum R X' Y' where
  toLinearMap := B
  root := ⟨fun p => p.1.1, fun p q h => Subtype.ext (inj₁ p.1 p.2 q.1 q.2 h)⟩
  coroot := ⟨fun p => p.1.2, fun p q h => Subtype.ext (inj₂ p.1 p.2 q.1 q.2 h)⟩
  root_coroot_two p := two p.1 p.2
  reflectionPerm p :=
    Involutive.toPerm (fun q => ⟨pairRefl B p.1 q.1, refl p.1 p.2 q.1 q.2⟩)
      (fun q => Subtype.ext (pairRefl_pairRefl B (two p.1 p.2) q.1))
  reflectionPerm_root _ _ := rfl
  reflectionPerm_coroot _ _ := rfl

theorem isReduced_ofPairs (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) [B.IsPerfPair] (R : Set (X' × Y'))
    (two : ∀ p ∈ R, B p.1 p.2 = 2) (refl : ∀ p ∈ R, ∀ q ∈ R, pairRefl B p q ∈ R)
    (inj₁ : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p = q)
    (inj₂ : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p = q)
    (h : ∀ p ∈ R, ∀ q ∈ R, ¬LinearIndependent ℤ ![p.1, q.1] → p.1 = q.1 ∨ p.1 = -q.1) :
    (ofPairs B R two refl inj₁ inj₂).IsReduced :=
  ⟨fun i j hij => h i.1 i.2 j.1 j.2 hij⟩

theorem range_ofPairs (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) [B.IsPerfPair] (R : Set (X' × Y'))
    (two : ∀ p ∈ R, B p.1 p.2 = 2) (refl : ∀ p ∈ R, ∀ q ∈ R, pairRefl B p q ∈ R)
    (inj₁ : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p = q)
    (inj₂ : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p = q) :
    Set.range (fun j => ((ofPairs B R two refl inj₁ inj₂).root j,
      (ofPairs B R two refl inj₁ inj₂).coroot j)) = R := by
  change Set.range (Subtype.val : R → X' × Y') = R
  exact Subtype.range_coe

end Pairs

/-- Two nonzero integer multiples of two families agree up to positive factors, possibly after a
change of sign of the second family. -/
theorem exists_pos_rel {κ : Type*} (A B : κ → ℤ) (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ e, u * A e = v * B e) : ∃ p q : ℤ, 0 < p ∧ 0 < q ∧
      ((∀ e, p * A e = q * B e) ∨ ∀ e, p * A e = q * -B e) := by
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · exact ⟨-u, -v, by omega, by omega, Or.inl fun e => by linear_combination -(h e)⟩
  · exact ⟨-u, v, by omega, by omega, Or.inr fun e => by linear_combination -(h e)⟩
  · exact ⟨u, -v, by omega, by omega, Or.inr fun e => by linear_combination h e⟩
  · exact ⟨u, v, hu, hv, Or.inl h⟩

/-- The value of a character `κ` of `Z` at the element `nc a`. -/
def value {ι Z G : Type*} [AddCommGroup Z] [CommGroup G] (nc : ι → Z) (κ : Multiplicative Z →* G)
    (a : ι) : G :=
  κ (Multiplicative.ofAdd (nc a))

namespace Twist

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {P : RootDatum ι X Y} (T : Twist P) [Fintype ι]

/-! ### The root with `S = 2` attached to a root -/

/-- The root `c a` if `S a = 1`, and `a` itself otherwise. -/
def cc (a : ι) : ι := if T.S a = 1 then T.c a else a

/-- The factor `2` if `S a = 1`, and `1` otherwise. -/
def scale (a : ι) : ℤ := if T.S a = 1 then 2 else 1

theorem S_cc (a : ι) : T.S (T.cc a) = 2 := by
  unfold cc
  split_ifs with h
  · exact T.S_c a h
  · exact (T.S_one_or_two a).resolve_left h

theorem N_cc (a : ι) : T.N (T.cc a) = T.N a := by
  unfold cc
  split_ifs with h
  · exact T.N_c a h
  · rfl

theorem Nc_cc (a : ι) : T.Nc (T.cc a) = T.Nc a := by
  unfold cc
  split_ifs with h
  · exact T.Nc_c a h
  · rfl

omit [Fintype ι] in
theorem scale_pos (a : ι) : 0 < T.scale a := by
  unfold scale
  split_ifs <;> norm_num

theorem scale_mul_S (a : ι) : T.scale a * T.S a = 2 := by
  unfold scale
  split_ifs with h
  · rw [h]; norm_num
  · rw [(T.S_one_or_two a).resolve_left h]; norm_num

theorem scale_pow (a : ι) (n : ℕ) : T.scale ((T.σ ^ n) a) = T.scale a := by
  unfold scale
  rw [T.S_pow]

theorem scale_neg (a : ι) : T.scale (P.reflectionPerm a a) = T.scale a := by
  unfold scale
  rw [T.S_neg]

theorem scale_W (c : ι) (hS : T.S c = 2) (b : ι) : T.scale (T.W c b) = T.scale b := by
  unfold scale
  rw [T.S_W c hS]

theorem pairing_cc (a : ι) {x : X} (hx : T.θ x = x) :
    P.toLinearMap x (P.coroot (T.cc a)) = T.scale a * P.toLinearMap x (P.coroot a) := by
  unfold cc scale
  split_ifs with h
  · rw [T.coroot_c a h, map_add, T.pairing_fixed' _ a hx]
    ring
  · rw [one_mul]

omit [Fintype ι] in
theorem map_pow_θ' {Y' : Type*} [AddCommGroup Y'] (π : Y →ₗ[ℤ] Y')
    (hπ : ∀ y, π (T.θ' y) = π y) (n : ℕ) (y : Y) : π ((T.θ' ^ n) y) = π y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, hπ, ih]

theorem map_coroot_cc {Y' : Type*} [AddCommGroup Y'] (π : Y →ₗ[ℤ] Y')
    (hπ : ∀ y, π (T.θ' y) = π y) (a : ι) :
    π (P.coroot (T.cc a)) = T.scale a • π (P.coroot a) := by
  unfold cc scale
  split_ifs with h
  · rw [T.coroot_c a h, map_add, T.coroot_pow, T.map_pow_θ' π hπ, two_smul]
  · rw [one_smul]

/-! ### Comparing orbit sums -/

omit [Fintype ι] in
/-- A relation between multiples of two orbit sums, seen on the pairings with coroot orbit
sums. -/
theorem rel_of_smul (a b : ι) (u v : ℤ) (h : u • T.N a = v • T.N b) (e : ι) :
    (u * T.per a) * P.toLinearMap (P.root a) (T.Nc e) =
      (v * T.per b) * P.toLinearMap (P.root b) (T.Nc e) := by
  have h1 := congrArg (fun x => (T.per e : ℤ) * P.toLinearMap x (P.coroot e)) h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have ha := T.per_mul_pairing_N a e
  have hb := T.per_mul_pairing_N b e
  linear_combination h1 - u * ha + v * hb

theorem eq_zero_of_smul_N (a : ι) (u : ℤ) (h : u • T.N a = 0) : u = 0 := by
  have h1 := congrArg (fun x => P.toLinearMap x (P.coroot a)) h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply,
    T.pairing_N_self] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (T.S_pos a).ne'

/-- Pairings with coroot orbit sums in a positive ratio put two roots in one orbit, unless one
of them lies in the orbit of the root `c` of the other. -/
theorem orbit_of_rel [P.IsReduced] (a b : ι)
    (hab : T.S a = 1 → ∀ n, P.root b ≠ P.root ((T.σ ^ n) (T.c a)))
    (hba : T.S b = 1 → ∀ n, P.root a ≠ P.root ((T.σ ^ n) (T.c b)))
    (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ e, p * P.toLinearMap (P.root a) (T.Nc e) = q * P.toLinearMap (P.root b) (T.Nc e)) :
    ∃ n, (T.σ ^ n) a = b := by
  rcases T.orbit_compare a b p q hp hq h with ⟨-, h1⟩ | ⟨-, hS, n, hn⟩ | ⟨-, hS, n, hn⟩
  · exact h1
  · exact absurd (congrArg P.root hn).symm (hab hS n)
  · exact absurd (congrArg P.root hn).symm (hba hS n)

/-! ### The root datum of scaled orbit sums -/

section Norm

variable {X' : Type*} [AddCommGroup X'] (ι' : X' →ₗ[ℤ] X) (E : ι → X')

theorem E_pow (hι' : Injective ι') (hE : ∀ a, ι' (E a) = T.scale a • T.N a) (a : ι) (n : ℕ) :
    E ((T.σ ^ n) a) = E a :=
  hι' (by rw [hE, hE, T.scale_pow, T.N_pow])

theorem E_neg (hι' : Injective ι') (hE : ∀ a, ι' (E a) = T.scale a • T.N a) (a : ι) :
    E (P.reflectionPerm a a) = -E a :=
  hι' (by rw [hE, map_neg, hE, T.scale_neg, T.N_neg, smul_neg])

end Norm

/-- The scaled orbit sums `E a` of a selected set of roots, together with the images of their
coroots, are the roots and coroots of a reduced root datum, provided the selection is stable under
the reflections `W (cc a)` and contains no root of an orbit of `c a`, up to sign, for a selected
`a` with `S a = 1`. -/
theorem exists_rootDatum [P.IsReduced] {X' Y' : Type u} [AddCommGroup X'] [AddCommGroup Y']
    (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) [B.IsPerfPair] (ι' : X' →ₗ[ℤ] X) (hι' : Injective ι')
    (π : Y →ₗ[ℤ] Y') (hB : ∀ x y, B x (π y) = P.toLinearMap (ι' x) y)
    (hπ : ∀ y, π (T.θ' y) = π y) (hN : ∀ a, ∃ x, ι' x = T.N a)
    (E : ι → X') (hE : ∀ a, ι' (E a) = T.scale a • T.N a) (sel : ι → Prop)
    (hrefl : ∀ a b, sel a → sel b → sel (T.W (T.cc a) b))
    (hex : ∀ a b, sel a → sel b → T.S a = 1 → ∀ n,
      b ≠ (T.σ ^ n) (T.c a) ∧ b ≠ P.reflectionPerm ((T.σ ^ n) (T.c a)) ((T.σ ^ n) (T.c a))) :
    ∃ (J : Type u) (_ : Finite J) (Q : RootDatum J X' Y'), Q.IsReduced ∧ Q.toLinearMap = B ∧
      Set.range (fun j => (Q.root j, Q.coroot j)) =
        {p | ∃ a, sel a ∧ (E a, π (P.coroot a)) = p} := by
  have hex' : ∀ a b, sel a → sel b → T.S a = 1 → ∀ n,
      P.root b ≠ P.root ((T.σ ^ n) (T.c a)) ∧ P.root b ≠ -P.root ((T.σ ^ n) (T.c a)) := by
    intro a b ha hb hS n
    refine ⟨fun h => (hex a b ha hb hS n).1 (P.root.injective h), fun h => ?_⟩
    apply (hex a b ha hb hS n).2
    apply P.root.injective
    rw [h, root_neg_self]
  clear hex
  set R : Set (X' × Y') := {p | ∃ a, sel a ∧ (E a, π (P.coroot a)) = p} with hR
  have hEB : ∀ a y, B (E a) (π y) = T.scale a * P.toLinearMap (T.N a) y := by
    intro a y
    rw [hB, hE, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hper : ∀ a, (0 : ℤ) < T.per a := fun a => by exact_mod_cast T.per_pos a
  have horbit : ∀ a n, ((E ((T.σ ^ n) a), π (P.coroot ((T.σ ^ n) a))) : X' × Y') =
      (E a, π (P.coroot a)) := by
    intro a n
    rw [T.E_pow ι' E hι' hE, T.coroot_pow, T.map_pow_θ' π hπ]
  have two : ∀ p ∈ R, B p.1 p.2 = 2 := by
    rintro _ ⟨a, -, rfl⟩
    rw [hEB, T.pairing_N_self, T.scale_mul_S]
  have refl : ∀ p ∈ R, ∀ q ∈ R, pairRefl B p q ∈ R := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨T.W (T.cc a) b, hrefl a b ha hb, ?_⟩
    have hS := T.S_cc a
    simp only [pairRefl, Prod.mk.injEq]
    constructor
    · apply hι'
      rw [hE, T.scale_W _ hS, T.N_W _ hS, T.N_cc, T.pairing_cc a (T.θ_N b), map_sub, map_smul,
        hE, hE, hEB]
      module
    · have hsum : ∑ i ∈ Finset.range (T.per (T.cc a)), P.pairing ((T.σ ^ i) (T.cc a)) b =
          P.toLinearMap (T.N a) (P.coroot b) := by
        rw [← T.N_cc a]
        unfold N
        rw [map_sum, LinearMap.sum_apply]
        rfl
      rw [T.coroot_W _ hS, map_sub, map_sum]
      simp_rw [map_smul, T.coroot_pow, T.map_pow_θ' π hπ, T.map_coroot_cc π hπ]
      rw [← Finset.sum_smul, hsum, hEB]
      module
  have hexa : ∀ a b, sel a → sel b → T.S a = 1 → ∀ n, P.root b ≠ P.root ((T.σ ^ n) (T.c a)) :=
    fun a b ha hb hS n => (hex' a b ha hb hS n).1
  have inj₁ : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p = q := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have h' : T.scale a • T.N a = T.scale b • T.N b := by
      rw [← hE, ← hE]
      exact congrArg ι' h
    obtain ⟨n, rfl⟩ := T.orbit_of_rel a b (hexa a b ha hb) (hexa b a hb ha) _ _
      (mul_pos (T.scale_pos a) (hper a)) (mul_pos (T.scale_pos b) (hper b))
      (T.rel_of_smul a b _ _ h')
    exact (horbit a n).symm
  have inj₂ : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p = q := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have h' : ∀ e, P.toLinearMap (T.N e) (P.coroot a) = P.toLinearMap (T.N e) (P.coroot b) := by
      intro e
      obtain ⟨x, hx⟩ := hN e
      rw [← hx, ← hB, ← hB]
      exact congrArg (B x) h
    obtain ⟨n, hn⟩ := T.flip.orbit_of_forall_eq a b h'
    have hn' : (T.σ ^ n) a = b := hn
    subst hn'
    exact (horbit a n).symm
  have hred : ∀ p ∈ R, ∀ q ∈ R, ¬LinearIndependent ℤ ![p.1, q.1] → p.1 = q.1 ∨ p.1 = -q.1 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hli
    rw [LinearIndependent.pair_iff] at hli
    push Not at hli
    obtain ⟨s, t, hst, hne⟩ := hli
    have hX : (s * T.scale a) • T.N a = (-(t * T.scale b)) • T.N b := by
      have h1 := congrArg ι' hst
      rw [map_add, map_smul, map_smul, hE, hE, map_zero] at h1
      rw [neg_smul, mul_smul, mul_smul, eq_neg_iff_add_eq_zero]
      exact h1
    have hs : s ≠ 0 := by
      intro hs0
      apply hne hs0
      have h2 : (t * T.scale b) • T.N b = 0 := by
        rw [hs0, zero_mul, zero_smul, neg_smul, eq_comm, neg_eq_zero] at hX
        exact hX
      rcases mul_eq_zero.mp (T.eq_zero_of_smul_N b _ h2) with h3 | h3
      · exact h3
      · exact absurd h3 (T.scale_pos b).ne'
    have ht : t ≠ 0 := by
      intro ht0
      apply hs
      have h2 : (s * T.scale a) • T.N a = 0 := by
        rw [ht0, zero_mul, neg_zero, zero_smul] at hX
        exact hX
      rcases mul_eq_zero.mp (T.eq_zero_of_smul_N a _ h2) with h3 | h3
      · exact h3
      · exact absurd h3 (T.scale_pos a).ne'
    have hu : s * T.scale a * T.per a ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs (T.scale_pos a).ne') (hper a).ne'
    have hv : -(t * T.scale b) * T.per b ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht (T.scale_pos b).ne')) (hper b).ne'
    obtain ⟨p, q, hp, hq, hrel⟩ := exists_pos_rel _ _ _ _ hu hv (T.rel_of_smul a b _ _ hX)
    rcases hrel with hrel | hrel
    · obtain ⟨n, rfl⟩ := T.orbit_of_rel a b (hexa a b ha hb) (hexa b a hb ha) p q hp hq hrel
      left
      exact (T.E_pow ι' E hι' hE a n).symm
    · have hrel' : ∀ e, p * P.toLinearMap (P.root a) (T.Nc e) =
          q * P.toLinearMap (P.root (P.reflectionPerm b b)) (T.Nc e) := by
        intro e
        rw [root_neg_self, map_neg, LinearMap.neg_apply]
        exact hrel e
      have hab : T.S a = 1 → ∀ n, P.root (P.reflectionPerm b b) ≠ P.root ((T.σ ^ n) (T.c a)) := by
        intro hS n h
        apply (hex' a b ha hb hS n).2
        rw [← h, root_neg_self, neg_neg]
      have hba : T.S (P.reflectionPerm b b) = 1 →
          ∀ n, P.root a ≠ P.root ((T.σ ^ n) (T.c (P.reflectionPerm b b))) := by
        intro hS n h
        have hS' : T.S b = 1 := by rwa [T.S_neg] at hS
        apply (hex' b a hb ha hS' n).2
        rw [h, T.root_pow, T.root_c_neg b hS', map_neg, ← T.root_pow]
      obtain ⟨n, hn⟩ := T.orbit_of_rel a _ hab hba p q hp hq hrel'
      right
      rw [← T.E_neg ι' E hι' hE, ← hn, T.E_pow ι' E hι' hE]
  have hfin : R.Finite := (Set.finite_range (fun a => (E a, π (P.coroot a)))).subset
    (by rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)
  exact ⟨R, hfin.to_subtype, ofPairs B R two refl inj₁ inj₂,
    isReduced_ofPairs B R two refl inj₁ inj₂ hred, rfl, range_ofPairs B R two refl inj₁ inj₂⟩

/-! ### The dual version -/

theorem flip_cc (a : ι) : T.flip.cc a = T.cc a := by
  unfold cc
  rw [T.flip_S]
  rfl

theorem flip_scale (a : ι) : T.flip.scale a = T.scale a := by
  unfold scale
  rw [T.flip_S]

/-- The dual form of `exists_rootDatum`: the images of the roots, together with the scaled coroot
orbit sums, are the roots and coroots of a reduced root datum. -/
theorem exists_rootDatum_dual [P.flip.IsReduced] {X' Y' : Type u} [AddCommGroup X']
    [AddCommGroup Y'] (B : X' →ₗ[ℤ] Y' →ₗ[ℤ] ℤ) [B.IsPerfPair] (ι' : Y' →ₗ[ℤ] Y)
    (hι' : Injective ι') (π : X →ₗ[ℤ] X') (hB : ∀ x y, B (π x) y = P.toLinearMap x (ι' y))
    (hπ : ∀ x, π (T.θ x) = π x) (hN : ∀ a, ∃ y, ι' y = T.Nc a)
    (E : ι → Y') (hE : ∀ a, ι' (E a) = T.scale a • T.Nc a) (sel : ι → Prop)
    (hrefl : ∀ a b, sel a → sel b → sel (T.W (T.cc a) b))
    (hex : ∀ a b, sel a → sel b → T.S a = 1 → ∀ n,
      b ≠ (T.σ ^ n) (T.c a) ∧ b ≠ P.reflectionPerm ((T.σ ^ n) (T.c a)) ((T.σ ^ n) (T.c a))) :
    ∃ (J : Type u) (_ : Finite J) (Q : RootDatum J X' Y'), Q.IsReduced ∧ Q.toLinearMap = B ∧
      Set.range (fun j => (Q.root j, Q.coroot j)) =
        {p | ∃ a, sel a ∧ (π (P.root a), E a) = p} := by
  obtain ⟨J, hJ, Q, hred, hQB, hR⟩ := T.flip.exists_rootDatum B.flip ι' hι' π
    (fun y x => hB x y) hπ hN E (fun a => by rw [T.flip_scale]; exact hE a) sel
    (fun a b ha hb => by rw [T.flip_cc]; exact hrefl a b ha hb)
    (fun a b ha hb hS n => hex a b ha hb (by rwa [T.flip_S] at hS) n)
  have : Module.IsReflexive ℤ X' := .of_isPerfPair B
  have : Module.IsReflexive ℤ Y' := .of_isPerfPair B.flip
  refine ⟨J, hJ, Q.flip, inferInstance, ?_, ?_⟩
  · change Q.toLinearMap.flip = B
    rw [hQB, LinearMap.flip_flip]
  · ext ⟨x, y⟩
    have h := Set.ext_iff.mp hR (y, x)
    simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.mk.injEq] at h ⊢
    change (∃ j, Q.coroot j = x ∧ Q.root j = y) ↔ _
    constructor
    · rintro ⟨j, hj1, hj2⟩
      obtain ⟨a, ha, h1, h2⟩ := h.mp ⟨j, hj2, hj1⟩
      exact ⟨a, ha, h2, h1⟩
    · rintro ⟨a, ha, h1, h2⟩
      obtain ⟨j, hj1, hj2⟩ := h.mpr ⟨a, ha, h2, h1⟩
      exact ⟨j, hj2, hj1⟩

/-! ### Long roots -/

/-- The roots in the orbit of `c b` for a root `b` with `S b = 1`. -/
def long (a : ι) : Prop := ∃ b, T.S b = 1 ∧ ∃ n, (T.σ ^ n) (T.c b) = a

theorem S_of_long {a : ι} (h : T.long a) : T.S a = 2 := by
  obtain ⟨b, hb, n, rfl⟩ := h
  rw [T.S_pow, T.S_c b hb]

theorem not_long_of_S {a : ι} (h : T.S a = 1) : ¬T.long a := fun hl => by
  have := T.S_of_long hl
  omega

theorem long_W_of (c : ι) (hS : T.S c = 2) {b : ι} (h : T.long b) : T.long (T.W c b) := by
  obtain ⟨b0, hb0, n, rfl⟩ := h
  exact ⟨T.W c b0, by rw [T.S_W c hS, hb0], n, by rw [← T.W_c c hS b0 hb0, T.W_pow c hS]⟩

theorem long_W (c : ι) (hS : T.S c = 2) (b : ι) : T.long (T.W c b) ↔ T.long b := by
  refine ⟨fun h => ?_, T.long_W_of c hS⟩
  have h' := T.long_W_of c hS h
  rwa [T.W_W c hS] at h'

omit [Fintype ι] in
theorem pow_neg (a : ι) (n : ℕ) :
    (T.σ ^ n) (P.reflectionPerm a a) = P.reflectionPerm ((T.σ ^ n) a) ((T.σ ^ n) a) :=
  P.root.injective (by rw [T.root_pow_neg, root_neg_self])

theorem c_neg (a : ι) (hS : T.S a = 1) :
    T.c (P.reflectionPerm a a) = P.reflectionPerm (T.c a) (T.c a) :=
  P.root.injective (by rw [T.root_c_neg a hS, root_neg_self])

theorem long_neg {a : ι} (h : T.long a) : T.long (P.reflectionPerm a a) := by
  obtain ⟨b, hb, n, rfl⟩ := h
  exact ⟨P.reflectionPerm b b, by rw [T.S_neg, hb], n, by rw [T.c_neg b hb, T.pow_neg]⟩

theorem even_pairing_c (a : ι) (hS : T.S a = 1) (b : ι) :
    Even (P.toLinearMap (P.root (T.c a)) (T.Nc b)) := by
  rw [T.root_c a hS, map_add, LinearMap.add_apply, T.pairing_fixed _ a (T.θ'_Nc b)]
  exact ⟨_, rfl⟩

theorem even_pairing_cc {a : ι} (h : T.S a = 1 ∨ T.long a) (b : ι) :
    Even (P.toLinearMap (P.root (T.cc a)) (T.Nc b)) := by
  rcases h with h | h
  · rw [cc, ite_eq_left h]
    exact T.even_pairing_c a h b
  · have h2 := T.S_of_long h
    rw [cc, ite_eq_right (by omega)]
    obtain ⟨a0, ha0, n, rfl⟩ := h
    rw [T.pairing_fixed n _ (T.θ'_Nc b)]
    exact T.even_pairing_c a0 ha0 b

/-! ### Selections by the values of a character on coroot orbit sums -/

section Value

variable {Z : Type*} [AddCommGroup Z] (ρ : Z →ₗ[ℤ] Y) (nc : ι → Z)

theorem nc_pow (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) (n : ℕ) :
    nc ((T.σ ^ n) a) = nc a :=
  hρ (by rw [hnc, hnc, T.Nc_pow])

theorem nc_neg (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) :
    nc (P.reflectionPerm a a) = -nc a :=
  hρ (by rw [hnc, map_neg, hnc, T.Nc_neg])

theorem nc_c (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) (hS : T.S a = 1) :
    nc (T.c a) = nc a :=
  hρ (by rw [hnc, hnc, T.Nc_c a hS])

theorem nc_cc (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) :
    nc (T.cc a) = nc a :=
  hρ (by rw [hnc, hnc, T.Nc_cc])

theorem nc_W (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (c : ι) (hS : T.S c = 2)
    (b : ι) : nc (T.W c b) = nc b - P.toLinearMap (P.root c) (T.Nc b) • nc c :=
  hρ (by rw [hnc, map_sub, map_smul, hnc, hnc, T.Nc_W c hS])

variable {G : Type*} [CommGroup G] [HasDistribNeg G] (κ : Multiplicative Z →* G)

omit [HasDistribNeg G] in
theorem value_pow (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) (n : ℕ) :
    value nc κ ((T.σ ^ n) a) = value nc κ a := by
  rw [value, value, T.nc_pow ρ nc hρ hnc]

omit [HasDistribNeg G] in
theorem value_neg (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) :
    value nc κ (P.reflectionPerm a a) = (value nc κ a)⁻¹ := by
  rw [value, value, T.nc_neg ρ nc hρ hnc, ofAdd_neg, map_inv]

omit [HasDistribNeg G] in
theorem value_c (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι) (hS : T.S a = 1) :
    value nc κ (T.c a) = value nc κ a := by
  rw [value, value, T.nc_c ρ nc hρ hnc a hS]

theorem value_W_cc (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a : ι)
    (ha : value nc κ a = 1 ∨ (value nc κ a = -1 ∧ (T.S a = 1 ∨ T.long a))) (b : ι) :
    value nc κ (T.W (T.cc a) b) = value nc κ b := by
  have h : value nc κ (T.W (T.cc a) b) = value nc κ b /
      value nc κ a ^ P.toLinearMap (P.root (T.cc a)) (T.Nc b) := by
    rw [value, value, value, T.nc_W ρ nc hρ hnc _ (T.S_cc a), T.nc_cc ρ nc hρ hnc, ofAdd_sub,
      ofAdd_zsmul, map_div, map_zpow]
  rw [h]
  rcases ha with ha | ⟨ha, hl⟩
  · rw [ha, one_zpow, div_one]
  · rw [ha, (T.even_pairing_cc hl b).neg_one_zpow, div_one]

/-- The endoscopic selection: the value is `-1` on the long roots and `1` on the others. -/
def endoSel (a : ι) : Prop :=
  (T.long a ∧ value nc κ a = -1) ∨ (¬T.long a ∧ value nc κ a = 1)

/-- The pre-endoscopic selection: the value is `-1` on the roots with `S = 1` and `1` on the
others. -/
def preSel (a : ι) : Prop :=
  (T.S a ≠ 1 ∧ value nc κ a = 1) ∨ (T.S a = 1 ∧ value nc κ a = -1)

theorem endoSel_W (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a b : ι)
    (ha : T.endoSel nc κ a) (hb : T.endoSel nc κ b) : T.endoSel nc κ (T.W (T.cc a) b) := by
  have hv : value nc κ (T.W (T.cc a) b) = value nc κ b := by
    refine T.value_W_cc ρ nc κ hρ hnc a ?_ b
    rcases ha with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact Or.inr ⟨h2, Or.inr h1⟩
    · exact Or.inl h2
  unfold endoSel
  rw [hv, T.long_W _ (T.S_cc a)]
  exact hb

theorem preSel_W (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a b : ι)
    (ha : T.preSel nc κ a) (hb : T.preSel nc κ b) : T.preSel nc κ (T.W (T.cc a) b) := by
  have hv : value nc κ (T.W (T.cc a) b) = value nc κ b := by
    refine T.value_W_cc ρ nc κ hρ hnc a ?_ b
    rcases ha with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h2, Or.inl h1⟩
  unfold preSel
  rw [hv, T.S_W _ (T.S_cc a)]
  exact hb

theorem endoSel_hex (hG : (-1 : G) ≠ 1) (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a b : ι)
    (ha : T.endoSel nc κ a) (hb : T.endoSel nc κ b) (hS : T.S a = 1) (n : ℕ) :
    b ≠ (T.σ ^ n) (T.c a) ∧ b ≠ P.reflectionPerm ((T.σ ^ n) (T.c a)) ((T.σ ^ n) (T.c a)) := by
  have hva : value nc κ a = 1 := by
    rcases ha with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (T.not_long_of_S hS)
    · exact h
  have hl : T.long ((T.σ ^ n) (T.c a)) := ⟨a, hS, n, rfl⟩
  have hvb : ∀ x, T.long x → T.endoSel nc κ x → value nc κ x = -1 := by
    rintro x hx (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd hx h
  have hv0 : value nc κ ((T.σ ^ n) (T.c a)) = 1 := by
    rw [T.value_pow ρ nc κ hρ hnc, T.value_c ρ nc κ hρ hnc a hS, hva]
  constructor
  · rintro rfl
    exact hG ((hvb _ hl hb).symm.trans hv0)
  · rintro rfl
    have h := hvb _ (T.long_neg hl) hb
    rw [T.value_neg ρ nc κ hρ hnc, hv0, inv_one] at h
    exact hG h.symm

theorem preSel_hex (hG : (-1 : G) ≠ 1) (hρ : Injective ρ) (hnc : ∀ a, ρ (nc a) = T.Nc a) (a b : ι)
    (ha : T.preSel nc κ a) (hb : T.preSel nc κ b) (hS : T.S a = 1) (n : ℕ) :
    b ≠ (T.σ ^ n) (T.c a) ∧ b ≠ P.reflectionPerm ((T.σ ^ n) (T.c a)) ((T.σ ^ n) (T.c a)) := by
  have hva : value nc κ a = -1 := by
    rcases ha with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd hS h
    · exact h
  have hS2 : T.S ((T.σ ^ n) (T.c a)) = 2 := by rw [T.S_pow, T.S_c a hS]
  have hvb : ∀ x, T.S x = 2 → T.preSel nc κ x → value nc κ x = 1 := by
    rintro x hx (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · omega
  have hv0 : value nc κ ((T.σ ^ n) (T.c a)) = -1 := by
    rw [T.value_pow ρ nc κ hρ hnc, T.value_c ρ nc κ hρ hnc a hS, hva]
  constructor
  · rintro rfl
    exact hG (hv0.symm.trans (hvb _ hS2 hb))
  · rintro rfl
    have h := hvb _ (by rw [T.S_neg, hS2]) hb
    rw [T.value_neg ρ nc κ hρ hnc, hv0, inv_neg_one] at h
    exact hG h

end Value

end Twist

end Langlands.Stabilization.TwistedElliptic.RootOrbit
