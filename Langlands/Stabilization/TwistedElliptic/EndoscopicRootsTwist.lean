import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsNorm

/-! # The twisted root datum of an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- The geometric root datum of an admissible torus, the permutation of its indices induced by
the twist and a regular cocharacter whose signs are preserved by the twist. -/
structure Geom where
  J : Type u
  fintype : Fintype J
  P : RootDatum J (Ch T.R.T) (Adelic.X T.R.T)
  isRootDatum : letI := isAffineHom_overClosure (L := L)
    IsRootDatumOf (T := geometric T.R.T)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) P
  reduced : P.IsReduced
  pairs_eq : pairs L.quasiSplit.isConnectedReductive T.R.t =
    Set.range (fun a => (P.root a, P.coroot a))
  σ : J ≃ J
  root_σ : ∀ j, P.root (σ j) = geomTorusMap T.twistT.inv ≫ P.root j
  coroot_σ : ∀ j, P.coroot (σ j) = P.coroot j ≫ geomTorusMap T.twistT.hom
  ν : Adelic.X T.R.T
  regular : letI := isAffineHom_overClosure (L := L)
    IsRegularCocharacter (T := geometric T.R.T)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) ν
  ν_twist : letI := isAffineHom_overClosure (L := L)
    ∀ α ∈ roots (T := geometric T.R.T)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t),
      (0 < latticePairing (geometric T.R.T) (geomTorusMap T.twistT.inv ≫ α) ν ↔
        0 < latticePairing (geometric T.R.T) α ν)

theorem nonempty_geom : Nonempty T.Geom := by
  obtain ⟨J, hJ, P, σ, hP, hred, hpairs, hroot, hcoroot⟩ := T.exists_geomRootDatum
  obtain ⟨ν, hreg, hν⟩ := T.exists_regular_twist
  exact ⟨⟨J, Fintype.ofFinite J, P, hP, hred, hpairs, σ, hroot, hcoroot, ν, hreg, hν⟩⟩

/-- The twist on characters. -/
def twistCh : Ch T.R.T ≃ₗ[ℤ] Ch T.R.T := (characterLattice.congr T.twistGeom).toIntLinearEquiv

/-- The twist on cocharacters. -/
def twistX : Adelic.X T.R.T ≃ₗ[ℤ] Adelic.X T.R.T :=
  (cocharacterLattice.congr T.twistGeom).toIntLinearEquiv

theorem twistCh_apply (χ : Ch T.R.T) : T.twistCh χ = geomTorusMap T.twistT.inv ≫ χ := rfl

theorem twistX_apply (y : Adelic.X T.R.T) : T.twistX y = y ≫ geomTorusMap T.twistT.hom := rfl

variable {T} (g : T.Geom)

attribute [instance] Geom.fintype

theorem Geom.toLinearMap_eq : g.P.toLinearMap = latticePairing (geometric T.R.T) :=
  g.isRootDatum.1

theorem Geom.root_mem (j : g.J) :
    letI := isAffineHom_overClosure (L := L)
    g.P.root j ∈ roots (T := geometric T.R.T)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) := by
  rw [← g.isRootDatum.2.1]
  exact Set.mem_range_self j

/-- The twist as an automorphism of the geometric root datum. -/
def Geom.twist : RootOrbit.Twist g.P where
  σ := g.σ
  θ := T.twistCh
  θ' := T.twistX
  root_σ := g.root_σ
  coroot_σ := g.coroot_σ
  pairing_θ x y := by
    rw [g.toLinearMap_eq]
    exact latticePairing_congr T.twistGeom x y
  ν := g.ν
  ν_ne i := by
    rw [g.toLinearMap_eq]
    exact g.regular _ (g.root_mem i)
  ν_σ i := by
    rw [g.toLinearMap_eq, g.root_σ]
    exact g.ν_twist _ (g.root_mem i)

theorem geomTorusMap_comp {S U V : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : S.toGrp ⟶ U.toGrp) (h : U.toGrp ⟶ V.toGrp) :
    geomTorusMap (f ≫ h) = geomTorusMap f ≫ geomTorusMap h :=
  (CommGroupScheme.baseChange (toAlgebraicClosure F)).map_comp (Additive.ofMul f) (Additive.ofMul h)

/-- Two semiconjugate self-maps have the same minimal periods along an injection. -/
theorem minimalPeriod_of_semiconj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {u : α → α} {w : β → β} (h : ∀ x, f (u x) = w (f x)) (x : α) :
    Function.minimalPeriod w (f x) = Function.minimalPeriod u x := by
  have hit : ∀ n y, w^[n] (f y) = f (u^[n] y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← h, ih]
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n => ?_
  change w^[n] (f x) = f x ↔ u^[n] x = x
  rw [hit, hf.eq_iff]

theorem Geom.exists_idx (a : T.Root) :
    ∃ j, g.P.root j = a.α ∧ g.P.coroot j = a.dual ≫ geomTorusMap T.R.r := by
  have h := a.actual
  rw [g.pairs_eq] at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩

/-- The index of a root in the geometric root datum. -/
def Geom.idx (a : T.Root) : g.J := (g.exists_idx a).choose

theorem Geom.root_idx (a : T.Root) : g.P.root (g.idx a) = a.α :=
  (g.exists_idx a).choose_spec.1

theorem Geom.coroot_idx (a : T.Root) :
    g.P.coroot (g.idx a) = a.dual ≫ geomTorusMap T.R.r :=
  (g.exists_idx a).choose_spec.2

theorem Geom.idx_eq_iff {a : T.Root} {j : g.J} : g.idx a = j ↔ g.P.root j = a.α :=
  ⟨fun h => h ▸ g.root_idx a, fun h => g.P.root.injective (by rw [g.root_idx, h])⟩

/-- A root is determined by its character. -/
theorem Root.ext' {a b : T.Root} (h : a.α = b.α) (h' : a.dual = b.dual) : a = b := by
  cases a
  cases b
  simp only at h h'
  subst h h'
  rfl

theorem Geom.root_eq_of_idx {a b : T.Root} (h : g.idx a = g.idx b) : a = b := by
  have h1 : a.α = b.α := by rw [← g.root_idx, h, g.root_idx]
  refine Root.ext' h1 (T.r_injective ?_)
  change a.dual ≫ geomTorusMap T.R.r = b.dual ≫ geomTorusMap T.R.r
  rw [← g.coroot_idx, h, g.coroot_idx]

/-- Every index of the geometric root datum is the index of a root. -/
theorem Geom.exists_root [CharZero F] (j : g.J) : ∃ a : T.Root, g.idx a = j := by
  obtain ⟨y, hy⟩ := T.exists_coroot_lift g.isRootDatum j
  let a : T.Root := ⟨g.P.root j, y, by rw [hy, g.pairs_eq]; exact ⟨j, rfl⟩⟩
  exact ⟨a, g.idx_eq_iff.mpr rfl⟩

theorem Geom.twistCh_iterate (n : ℕ) (j : g.J) :
    (fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x)^[n] (g.P.root j) =
      g.P.root ((g.σ ^ n) j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, Equiv.Perm.mul_apply, ← ih, ← g.root_σ]

theorem Geom.period_eq (a : T.Root) : a.period = g.twist.per (g.idx a) := by
  unfold Root.period RootOrbit.Twist.per
  rw [← g.root_idx a]
  exact minimalPeriod_of_semiconj g.P.root.injective (fun x => g.root_σ x) (g.idx a)

theorem Geom.rootSum_eq (a : T.Root) : a.rootSum = g.twist.N (g.idx a) := by
  unfold Root.rootSum RootOrbit.Twist.N
  rw [g.period_eq a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← g.root_idx a, g.twistCh_iterate]
  rfl

theorem r_twist_geom :
    geomTorusMap T.twistSc.hom ≫ geomTorusMap T.R.r = geomTorusMap T.R.r ≫ geomTorusMap T.twistT.hom := by
  rw [← geomTorusMap_comp, ← geomTorusMap_comp, T.r_twist]

theorem Geom.corootSum_r (a : T.Root) :
    a.corootSum ≫ geomTorusMap T.R.r = g.twist.Nc (g.idx a) := by
  unfold Root.corootSum RootOrbit.Twist.Nc
  rw [g.period_eq a, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ (n : ℕ) (y : Adelic.X T.R.Tsc),
      ((fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[n] y) ≫
        geomTorusMap T.R.r =
      (fun x : Adelic.X T.R.T => x ≫ geomTorusMap T.twistT.hom)^[n] (y ≫ geomTorusMap T.R.r) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Category.assoc,
        r_twist_geom, ← Category.assoc]
  rw [key, ← g.coroot_idx a]
  have hc : ∀ (n : ℕ) (j : g.J),
      (fun x : Adelic.X T.R.T => x ≫ geomTorusMap T.twistT.hom)^[n] (g.P.coroot j) =
        g.P.coroot ((g.σ ^ n) j) := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      rw [Function.iterate_succ_apply, pow_succ, Equiv.Perm.mul_apply, ← ih, ← g.coroot_σ]
  exact hc i _

theorem geomTorusMap_id (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    geomTorusMap (𝟙 S.toGrp) = 𝟙 (geometric S) :=
  (CommGroupScheme.baseChange (toAlgebraicClosure F)).map_id S

theorem iterate_twistSc_r (n : ℕ) (y : Adelic.X T.R.Tsc) :
    ((fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[n] y) ≫
      geomTorusMap T.R.r =
    (fun x : Adelic.X T.R.T => x ≫ geomTorusMap T.twistT.hom)^[n] (y ≫ geomTorusMap T.R.r) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Category.assoc,
      r_twist_geom, ← Category.assoc]

theorem Geom.coroot_iterate (n : ℕ) (j : g.J) :
    (fun x : Adelic.X T.R.T => x ≫ geomTorusMap T.twistT.hom)^[n] (g.P.coroot j) =
      g.P.coroot ((g.σ ^ n) j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, Equiv.Perm.mul_apply, ← ih, ← g.coroot_σ]

include g in
/-- The coroot orbit sum in the simply connected torus is fixed by its twist. -/
theorem Geom.corootSum_twist (a : T.Root) :
    a.corootSum ≫ geomTorusMap T.twistSc.hom = a.corootSum := by
  have hp : (fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[a.period] a.dual =
      a.dual := by
    apply T.r_injective
    change _ ≫ geomTorusMap T.R.r = a.dual ≫ geomTorusMap T.R.r
    rw [iterate_twistSc_r, ← g.coroot_idx, g.coroot_iterate, g.period_eq]
    exact congrArg g.P.coroot (g.twist.pow_per (g.idx a))
  unfold Root.corootSum
  rw [Preadditive.sum_comp]
  have hterm : ∀ i : ℕ,
      (fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[i] a.dual ≫
        geomTorusMap T.twistSc.hom =
      (fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[i + 1] a.dual := by
    intro i
    rw [Function.iterate_succ_apply']
  simp_rw [hterm]
  exact RootOrbit.sum_range_shift_one
    (fun i => (fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[i] a.dual) _ hp

theorem Geom.twist_N (j : g.J) : geomTorusMap T.twistT.hom ≫ g.twist.N j = g.twist.N j := by
  have h : geomTorusMap T.twistT.inv ≫ g.twist.N j = g.twist.N j := g.twist.θ_N j
  conv_lhs => rw [← h]
  rw [← Category.assoc, ← geomTorusMap_comp, Iso.hom_inv_id, geomTorusMap_id, Category.id_comp]

include g in
/-- The orbit sums of a root descend to the coinvariant torus and to the fixed torus. -/
theorem Geom.exists_norms (a : T.Root) : ∃ p, a.Norms p := by
  obtain ⟨ψ, hψ⟩ := T.exists_norm_factor _ (g.twist_N (g.idx a))
  obtain ⟨z, hz⟩ := T.exists_j_factor _ (g.corootSum_twist a)
  exact ⟨(ψ, z), by rw [hψ, g.rootSum_eq], hz⟩

theorem Root.norms_unique (a : T.Root) {p q : Ch T.coinv × Adelic.X T.Usc}
    (hp : a.Norms p) (hq : a.Norms q) : p = q :=
  Prod.ext (T.norm_comp_injective (hp.1.trans hq.1.symm))
    (T.j_comp_injective (hp.2.trans hq.2.symm))

/-- Restriction of characters to the fixed torus of the simply connected cover. -/
def resCh (χ : Ch T.R.T) : Ch T.Usc := geomTorusMap T.j ≫ geomTorusMap T.R.r ≫ χ

theorem resCh_add (χ ψ : Ch T.R.T) : resCh (χ + ψ) = resCh χ + resCh ψ := by
  unfold resCh
  rw [Preadditive.comp_add, Preadditive.comp_add]

theorem pairing_resCh (χ : Ch T.R.T) (z : Adelic.X T.Usc) :
    latticePairing (geometric T.Usc) (resCh χ) z =
      latticePairing (geometric T.R.T) χ (z ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r) := by
  rw [latticePairing_apply, latticePairing_apply, resCh]
  simp only [Category.assoc]

theorem r_twist_inv : T.R.r ≫ T.twistT.inv = T.twistSc.inv ≫ T.R.r := by
  rw [Iso.comp_inv_eq, Category.assoc, T.r_twist, Iso.inv_hom_id_assoc]

theorem j_twist_inv : T.j ≫ T.twistSc.inv = T.j := by
  rw [Iso.comp_inv_eq, T.j_twist]

theorem resCh_twist (χ : Ch T.R.T) : resCh (geomTorusMap T.twistT.inv ≫ χ) = resCh χ := by
  unfold resCh
  rw [← Category.assoc (geomTorusMap T.R.r), ← geomTorusMap_comp, T.r_twist_inv, geomTorusMap_comp,
    ← Category.assoc, ← Category.assoc, ← geomTorusMap_comp, T.j_twist_inv, Category.assoc]

theorem Geom.resCh_pow (n : ℕ) (j : g.J) : resCh (g.P.root ((g.σ ^ n) j)) = resCh (g.P.root j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, g.root_σ, resCh_twist, ih]

theorem Geom.resCh_c (j : g.J) (hS : g.twist.S j = 1) :
    resCh (g.P.root (g.twist.c j)) = resCh (g.P.root j) + resCh (g.P.root j) := by
  rw [g.twist.root_c j hS, resCh_add]
  congr 1
  exact g.resCh_pow _ j

include g in
theorem Geom.Nc_eq (a : T.Root) {p : Ch T.coinv × Adelic.X T.Usc} (hp : a.Norms p) :
    p.2 ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r = g.twist.Nc (g.idx a) := by
  rw [← Category.assoc, hp.2, g.corootSum_r]

/-- Pairings with coroot orbit sums are pairings of restrictions with descended coroot orbit
sums. -/
theorem Geom.pairing_Nc [CharZero F] (χ ψ : Ch T.R.T) (h : resCh χ = resCh ψ) (e : g.J) :
    g.P.toLinearMap χ (g.twist.Nc e) = g.P.toLinearMap ψ (g.twist.Nc e) := by
  obtain ⟨a, rfl⟩ := g.exists_root e
  obtain ⟨p, hp⟩ := g.exists_norms a
  rw [← g.Nc_eq a hp, g.toLinearMap_eq, ← pairing_resCh, ← pairing_resCh, h]

theorem Geom.short_iff [CharZero F] (a : T.Root) : a.Short ↔ g.twist.S (g.idx a) = 1 := by
  have := g.reduced
  constructor
  · rintro ⟨b, hb⟩
    refine (g.twist.orbit_of_forall_two (g.idx a) (g.idx b) fun e => ?_).1
    have h := g.pairing_Nc (g.P.root (g.idx a) + g.P.root (g.idx a)) (g.P.root (g.idx b))
      (by rw [resCh_add, g.root_idx, g.root_idx]; exact hb) e
    rw [map_add, LinearMap.add_apply] at h
    rw [two_mul]
    exact h
  · intro hS
    obtain ⟨b, hb⟩ := g.exists_root (g.twist.c (g.idx a))
    refine ⟨b, ?_⟩
    have h := g.resCh_c (g.idx a) hS
    rw [← hb, g.root_idx, g.root_idx] at h
    exact h.symm

theorem Geom.long_iff [CharZero F] (a : T.Root) : a.Long ↔ g.twist.long (g.idx a) := by
  have := g.reduced
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hS, n, hn⟩ := g.twist.orbit_of_forall_two (g.idx b) (g.idx a) fun e => by
      have h := g.pairing_Nc (g.P.root (g.idx b) + g.P.root (g.idx b)) (g.P.root (g.idx a))
        (by rw [resCh_add, g.root_idx, g.root_idx]; exact hb) e
      rw [map_add, LinearMap.add_apply] at h
      rw [two_mul]
      exact h
    exact ⟨g.idx b, hS, n, hn⟩
  · rintro ⟨b0, hS, n, hn⟩
    obtain ⟨b, rfl⟩ := g.exists_root b0
    refine ⟨b, ?_⟩
    have h := g.resCh_c (g.idx b) hS
    have hn' : (g.σ ^ n) (g.twist.c (g.idx b)) = g.idx a := hn
    rw [← g.resCh_pow n, hn', g.root_idx, g.root_idx] at h
    exact h.symm

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
