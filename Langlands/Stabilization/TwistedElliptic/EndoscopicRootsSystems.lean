import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsOrbit

/-! # The endoscopic and pre-endoscopic root data of an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}
  (g : T.Geom)

/-- A root with index `j`. -/
def Geom.rootOf (j : g.J) : T.Root := (g.exists_root j).choose

theorem Geom.idx_rootOf (j : g.J) : g.idx (g.rootOf j) = j := (g.exists_root j).choose_spec

/-- The descended orbit sums of the root with index `j`. -/
def Geom.normsOf (j : g.J) : Ch T.coinv × Adelic.X T.Usc := (g.exists_norms (g.rootOf j)).choose

theorem Geom.normsOf_spec (j : g.J) : (g.rootOf j).Norms (g.normsOf j) :=
  (g.exists_norms (g.rootOf j)).choose_spec

/-- The orbit root with index `j`. -/
def Geom.orbitOf (j : g.J) : T.OrbitRoot :=
  ⟨g.rootOf j, (g.normsOf j).1, (g.normsOf j).2, g.normsOf_spec j⟩

theorem Geom.idx_orbitOf (j : g.J) : g.idx (g.orbitOf j).toRoot = j := g.idx_rootOf j

theorem Geom.orbitOf_idx (o : T.OrbitRoot) : g.orbitOf (g.idx o.toRoot) = o := by
  have h1 : g.rootOf (g.idx o.toRoot) = o.toRoot := g.root_eq_of_idx (g.idx_rootOf _)
  have h2 : g.normsOf (g.idx o.toRoot) = (o.normRoot, o.normCoroot) := by
    apply (g.rootOf (g.idx o.toRoot)).norms_unique (g.normsOf_spec _)
    rw [h1]
    exact o.norms
  obtain ⟨r, nr, nc, hn⟩ := o
  simp only at h1 h2
  unfold Geom.orbitOf
  simp only [h2]
  congr

theorem Geom.setOf_orbit {β : Type*} (Q : T.OrbitRoot → Prop) (f : T.OrbitRoot → β) :
    {p | ∃ o : T.OrbitRoot, Q o ∧ f o = p} = {p | ∃ j, Q (g.orbitOf j) ∧ f (g.orbitOf j) = p} := by
  ext p
  constructor
  · rintro ⟨o, h1, h2⟩
    exact ⟨g.idx o.toRoot, by rw [g.orbitOf_idx]; exact h1, by rw [g.orbitOf_idx]; exact h2⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨_, h1, h2⟩

/-- Pushforward of cocharacters of the fixed torus to the torus. -/
def toTorusX : Adelic.X T.Usc →ₗ[ℤ] Adelic.X T.R.T :=
  (AddMonoidHom.mk' (fun z => z ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap

omit [CharZero F] in
theorem toTorusX_injective : Function.Injective (toTorusX (T := T)) := by
  intro z z' h
  apply T.j_comp_injective
  apply T.r_injective
  change (z ≫ geomTorusMap T.j) ≫ geomTorusMap T.R.r = (z' ≫ geomTorusMap T.j) ≫ geomTorusMap T.R.r
  rw [Category.assoc, Category.assoc]
  exact h

theorem Geom.toTorusX_normsOf (j : g.J) : toTorusX (g.normsOf j).2 = g.twist.Nc j := by
  have h := g.Nc_eq (g.rootOf j) (g.normsOf_spec j)
  rw [g.idx_rootOf] at h
  exact h

theorem Geom.norm_normsOf (j : g.J) : geomTorusMap T.norm ≫ (g.normsOf j).1 = g.twist.N j := by
  rw [(g.normsOf_spec j).1, g.rootSum_eq, g.idx_rootOf]

theorem Geom.value_orbitOf (κ : T.DualPoint) (j : g.J) :
    (g.orbitOf j).value κ = RootOrbit.value (fun j => (g.normsOf j).2) κ.val j := rfl

theorem Geom.sign_orbitOf (κ : T.DualPoint) (j : g.J) :
    (g.orbitOf j).value κ = (g.orbitOf j).toRoot.sign ↔
      g.twist.endoSel (fun j => (g.normsOf j).2) κ.val j := by
  classical
  rw [g.value_orbitOf]
  unfold Root.sign RootOrbit.Twist.endoSel
  have hl := g.long_iff (g.orbitOf j).toRoot
  rw [g.idx_orbitOf] at hl
  by_cases h : g.twist.long j
  · rw [ite_eq_left (hl.mpr h)]
    exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => h'.elim (fun h'' => h''.2) (fun h'' => absurd h h''.1)⟩
  · rw [ite_eq_right (fun h' => h (hl.mp h'))]
    exact ⟨fun h' => Or.inr ⟨h, h'⟩, fun h' => h'.elim (fun h'' => absurd h''.1 h) (fun h'' => h''.2)⟩

theorem Geom.short_orbitOf (j : g.J) : (g.orbitOf j).toRoot.Short ↔ g.twist.S j = 1 := by
  rw [g.short_iff, g.idx_orbitOf]

theorem Geom.scale_orbitOf (j : g.J) : ((g.orbitOf j).toRoot.scale : ℤ) = g.twist.scale j := by
  rw [g.scale_eq, g.idx_orbitOf]

theorem Geom.preSelects_orbitOf (κ : T.DualPoint) (j : g.J) :
    (g.orbitOf j).preSelects κ ↔ g.twist.preSel (fun j => (g.normsOf j).2) κ.val j := by
  unfold OrbitRoot.preSelects RootOrbit.Twist.preSel
  rw [g.value_orbitOf, g.short_orbitOf]

theorem neg_one_ne_one_units : (-1 : ℂˣ) ≠ 1 := fun h => by
  have h1 := congrArg Units.val h
  norm_num at h1

/-- Pulling back characters of the coinvariant torus to the torus. -/
def fromCoinv : Ch T.coinv →ₗ[ℤ] Ch T.R.T :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun ψ => geomTorusMap T.norm ≫ ψ
      map_zero' := Limits.comp_zero
      map_add' := fun χ ψ => Preadditive.comp_add (geometric T.R.T) (geometric T.coinv) _
        (geomTorusMap T.norm) χ ψ }

/-- Pushing cocharacters of the torus forward to the coinvariant torus. -/
def toCoinvX : Adelic.X T.R.T →ₗ[ℤ] Adelic.X T.coinv :=
  (AddMonoidHom.mk' (fun y => y ≫ geomTorusMap T.norm)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap

theorem Geom.endoPair_orbitOf (j : g.J) :
    (g.orbitOf j).endoPair = (g.twist.scale j • (g.normsOf j).1, toCoinvX (g.P.coroot j)) := by
  unfold OrbitRoot.endoPair Root.projected
  rw [← natCast_zsmul, g.scale_orbitOf]
  congr 1
  change (g.rootOf j).dual ≫ geomTorusMap T.R.r ≫ geomTorusMap T.norm =
    g.P.coroot j ≫ geomTorusMap T.norm
  rw [← Category.assoc, ← g.coroot_idx, g.idx_rootOf]

omit [CharZero F] in
theorem isPerfPair_coinv : (latticePairing (geometric T.coinv)).IsPerfPair :=
  (Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure T.coinv
    T.torusCoinv).isPerfPair_latticePairing

include g in
/-- The endoscopic pairs form a reduced root datum. -/
theorem Geom.endo_reduced (κ : T.DualPoint) : Reduced (T.endoPairs κ) := by
  have := g.reduced
  have := isPerfPair_coinv (T := T)
  have hnc : ∀ j, toTorusX ((fun j => (g.normsOf j).2) j) = g.twist.Nc j := g.toTorusX_normsOf
  obtain ⟨J', hJ', Q, hred, hB, hR⟩ := g.twist.exists_rootDatum
    (latticePairing (geometric T.coinv)) fromCoinv T.norm_comp_injective toCoinvX
    (fun x y => by rw [g.toLinearMap_eq]; exact pairing_norm x y)
    (fun y => by
      change (y ≫ geomTorusMap T.twistT.hom) ≫ geomTorusMap T.norm = y ≫ geomTorusMap T.norm
      rw [Category.assoc, ← geomTorusMap_comp, T.twist_norm])
    (fun j => ⟨_, g.norm_normsOf j⟩)
    (fun j => g.twist.scale j • (g.normsOf j).1)
    (fun j => by
      rw [map_zsmul]
      exact congrArg _ (g.norm_normsOf j))
    (g.twist.endoSel (fun j => (g.normsOf j).2) κ.val)
    (fun a b ha hb => g.twist.endoSel_W toTorusX _ κ.val toTorusX_injective hnc a b ha hb)
    (fun a b ha hb hS n => g.twist.endoSel_hex toTorusX _ κ.val neg_one_ne_one_units
      toTorusX_injective hnc a b ha hb hS n)
  refine ⟨J', hJ', Q, hred, hB, ?_⟩
  rw [hR, endoPairs, g.setOf_orbit]
  ext p
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (g.sign_orbitOf κ j).mpr hj, g.endoPair_orbitOf j⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (g.sign_orbitOf κ j).mp hj, (g.endoPair_orbitOf j).symm⟩

/-- Restriction of characters to the fixed torus, as a linear map. -/
def resChLin : Ch T.R.T →ₗ[ℤ] Ch T.Usc :=
  AddMonoidHom.toIntLinearMap
    { toFun := resCh
      map_zero' := by unfold resCh; rw [Limits.comp_zero, Limits.comp_zero]
      map_add' := resCh_add }

omit [CharZero F] in
theorem isPerfPair_Usc : (latticePairing (geometric T.Usc)).IsPerfPair :=
  (Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure T.Usc
    T.torusUsc).isPerfPair_latticePairing

theorem Geom.prePair_orbitOf (j : g.J) :
    (g.orbitOf j).prePair = (resChLin (g.P.root j), g.twist.scale j • (g.normsOf j).2) := by
  unfold OrbitRoot.prePair
  rw [← natCast_zsmul, g.scale_orbitOf]
  congr 1
  change resCh (g.rootOf j).α = resCh (g.P.root j)
  rw [← g.root_idx, g.idx_rootOf]

include g in
/-- The pre-endoscopic pairs form a reduced root datum. -/
theorem Geom.pre_reduced (κ : T.DualPoint) : Reduced (T.prePairs κ) := by
  have := g.reduced
  have := isPerfPair_Usc (T := T)
  have : Module.IsReflexive ℤ (Adelic.X T.R.T) := .of_isPerfPair g.P.toLinearMap.flip
  have : Module.IsReflexive ℤ (Ch T.R.T) := .of_isPerfPair g.P.toLinearMap
  have : Module.IsTorsionFree ℤ (Adelic.X T.R.T) := inferInstance
  have : Module.IsTorsionFree ℤ (Ch T.R.T) := inferInstance
  have : g.P.flip.IsReduced := RootPairing.instFlipIsReduced (P := g.P)
  have hnc : ∀ j, toTorusX ((fun j => (g.normsOf j).2) j) = g.twist.Nc j := g.toTorusX_normsOf
  obtain ⟨J', hJ', Q, hred, hB, hR⟩ := g.twist.exists_rootDatum_dual
    (latticePairing (geometric T.Usc)) toTorusX toTorusX_injective resChLin
    (fun x y => by rw [g.toLinearMap_eq]; exact pairing_resCh x y)
    (fun x => resCh_twist x)
    (fun j => ⟨_, hnc j⟩)
    (fun j => g.twist.scale j • (g.normsOf j).2)
    (fun j => by
      rw [map_zsmul]
      exact congrArg _ (hnc j))
    (g.twist.preSel (fun j => (g.normsOf j).2) κ.val)
    (fun a b ha hb => g.twist.preSel_W toTorusX _ κ.val toTorusX_injective hnc a b ha hb)
    (fun a b ha hb hS n => g.twist.preSel_hex toTorusX _ κ.val neg_one_ne_one_units
      toTorusX_injective hnc a b ha hb hS n)
  refine ⟨J', hJ', Q, hred, hB, ?_⟩
  rw [hR, prePairs, g.setOf_orbit]
  ext p
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (g.preSelects_orbitOf κ j).mpr hj, g.prePair_orbitOf j⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (g.preSelects_orbitOf κ j).mp hj, (g.prePair_orbitOf j).symm⟩

include g in
/-- The second components of the pre-endoscopic pairs are Labesse's generators. -/
theorem Geom.preCoroots_eq (κ : T.DualPoint) : Prod.snd '' T.prePairs κ = T.preCoroots κ := by
  have hnc : ∀ j, toTorusX ((fun j => (g.normsOf j).2) j) = g.twist.Nc j := g.toTorusX_normsOf
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact T.prePair_mem κ hp
  · rintro x ⟨o, ho⟩
    rw [← g.orbitOf_idx o] at ho
    set j := g.idx o.toRoot
    have hv : ∀ i, (g.orbitOf i).value κ = RootOrbit.value (fun j => (g.normsOf j).2) κ.val i :=
      fun i => rfl
    have hsnd : ∀ i, ((g.orbitOf i).prePair).2 = g.twist.scale i • (g.normsOf i).2 :=
      fun i => congrArg Prod.snd (g.prePair_orbitOf i)
    have hnorm : ∀ i, (g.orbitOf i).normCoroot = (g.normsOf i).2 := fun i => rfl
    have hsel : ∀ i, g.twist.preSel (fun j => (g.normsOf j).2) κ.val i →
        g.twist.scale i • (g.normsOf i).2 ∈ Prod.snd '' T.prePairs κ := fun i hi =>
      ⟨(g.orbitOf i).prePair, ⟨g.orbitOf i, (g.preSelects_orbitOf κ i).mpr hi, rfl⟩, hsnd i⟩
    rcases ho with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
    · rw [hv] at h1
      by_cases hS : g.twist.S j = 1
      · have hS2 : g.twist.S (g.twist.c j) = 2 := g.twist.S_c j hS
        have h := hsel (g.twist.c j) (Or.inl ⟨by omega, by
          rw [g.twist.value_c toTorusX _ κ.val toTorusX_injective hnc j hS]; exact h1⟩)
        rw [show g.twist.scale (g.twist.c j) = 1 by unfold RootOrbit.Twist.scale; rw [ite_eq_right (by omega)],
          one_smul, g.twist.nc_c toTorusX _ toTorusX_injective hnc j hS] at h
        rw [hnorm]
        exact h
      · have h := hsel j (Or.inl ⟨hS, h1⟩)
        rw [show g.twist.scale j = 1 by unfold RootOrbit.Twist.scale; rw [ite_eq_right hS], one_smul] at h
        rw [hnorm]
        exact h
    · rw [hv] at h1
      rw [hnorm]
      rcases h2 with h2 | h2
      · rw [g.short_orbitOf] at h2
        have h := hsel j (Or.inr ⟨h2, h1⟩)
        rw [show g.twist.scale j = 2 by unfold RootOrbit.Twist.scale; rw [ite_eq_left h2], two_smul] at h
        exact h
      · have hl := (g.long_iff _).mp h2
        rw [g.idx_orbitOf] at hl
        obtain ⟨b, hb, n, hn⟩ := hl
        have hvb : RootOrbit.value (fun j => (g.normsOf j).2) κ.val b = -1 := by
          rw [← g.twist.value_c toTorusX _ κ.val toTorusX_injective hnc b hb,
            ← g.twist.value_pow toTorusX _ κ.val toTorusX_injective hnc _ n, hn]
          exact h1
        have hncb : (g.normsOf b).2 = (g.normsOf j).2 := by
          rw [← g.twist.nc_c toTorusX _ toTorusX_injective hnc b hb,
            ← g.twist.nc_pow toTorusX _ toTorusX_injective hnc _ n]
          exact congrArg (fun i => (g.normsOf i).2) hn
        have h := hsel b (Or.inr ⟨hb, hvb⟩)
        rw [show g.twist.scale b = 2 by unfold RootOrbit.Twist.scale; rw [ite_eq_left hb], two_smul,
          hncb] at h
        exact h

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
