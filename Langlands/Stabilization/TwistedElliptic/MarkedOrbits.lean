import Langlands.Stabilization.TwistedElliptic.MarkedLattice

/-! # Transport of endoscopic root pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex.Frame

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}
  (B : Frame T S)

theorem orbits (T : EndoscopicTorus L) : T.OrbitProperties := by
  obtain ⟨g⟩ := T.nonempty_geom
  exact g.orbitProperties

theorem exists_root (a : T.Root) : ∃ b : S.Root, b.α = B.t.inv ≫ a.α ∧
    b.dual ≫ geomTorusMap S.R.r = (a.dual ≫ geomTorusMap T.R.r) ≫ B.t.hom := by
  have h := (B.roots (a.α, a.dual ≫ geomTorusMap T.R.r)).mp a.actual
  obtain ⟨b,hb,_⟩ := (orbits S).1 _ h
  exact ⟨b,congrArg Prod.fst hb,congrArg Prod.snd hb⟩

def root (a : T.Root) : S.Root := (B.exists_root a).choose

theorem root_char (a : T.Root) : (B.root a).α = B.t.inv ≫ a.α := (B.exists_root a).choose_spec.1

theorem root_dual (a : T.Root) : (B.root a).dual ≫ geomTorusMap S.R.r =
    (a.dual ≫ geomTorusMap T.R.r) ≫ B.t.hom := (B.exists_root a).choose_spec.2

theorem symm_root (a : T.Root) : B.symm.root (B.root a) = a := by
  obtain ⟨g⟩ := T.nonempty_geom
  apply g.root_eq_of_idx
  rw [g.idx_eq_iff, g.root_idx, B.symm.root_char, B.root_char]
  simp [symm]

theorem pairing (a : T.Root) (ν : X T.Usc) :
    latticePairing (geometric S.Usc) (B.root a).restricted (B.move ν) =
    latticePairing (geometric T.Usc) a.restricted ν := by
  change latticePairing _ (resCh (B.root a).α) _ = latticePairing _ (resCh a.α) _
  rw [pairing_resCh, pairing_resCh]
  change latticePairing _ (B.root a).α (toTorusX (B.move ν)) = latticePairing _ a.α (toTorusX ν)
  rw [B.move_spec, B.root_char, latticePairing_apply, latticePairing_apply]
  simp

theorem double (a b : T.Root) (h : a.restricted + a.restricted = b.restricted) :
    (B.root a).restricted + (B.root a).restricted = (B.root b).restricted := by
  let := isPerfPair_Usc (T := S)
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing (geometric S.Usc))).1
  ext ν
  obtain ⟨z,rfl⟩ := B.linear.surjective ν
  change latticePairing _ _ (B.move z) = latticePairing _ _ (B.move z)
  rw [map_add, LinearMap.add_apply, B.pairing, B.pairing, ← LinearMap.add_apply, ← map_add, h]

theorem short (a : T.Root) : (B.root a).Short ↔ a.Short := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨B.symm.root b, by simpa only [B.symm_root] using B.symm.double _ _ hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨B.root b, B.double _ _ hb⟩

theorem long (a : T.Root) : (B.root a).Long ↔ a.Long := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨B.symm.root b, by simpa only [B.symm_root] using B.symm.double _ _ hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨B.root b, B.double _ _ hb⟩

omit [CharZero F] in
theorem pull_twist (χ : Ch T.R.T) : B.t.inv ≫ geomTorusMap T.twistT.inv ≫ χ =
    geomTorusMap S.twistT.inv ≫ B.t.inv ≫ χ := by
  have h : B.t.inv ≫ geomTorusMap T.twistT.inv = geomTorusMap S.twistT.inv ≫ B.t.inv := by
    apply (cancel_epi B.t.hom).mp
    apply (cancel_mono B.t.hom).mp
    rw [Iso.hom_inv_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc
      _ = geomTorusMap T.twistT.inv ≫ B.t.hom ≫ geomTorusMap S.twistT.hom ≫
            geomTorusMap S.twistT.inv := by
          rw [← geomTorusMap_comp, Iso.hom_inv_id, geomTorusMap_id, Category.comp_id]
      _ = _ := by rw [← Category.assoc B.t.hom, ← B.twist, Category.assoc, ← Category.assoc,
                    ← geomTorusMap_comp, Iso.inv_hom_id, geomTorusMap_id, Category.id_comp]
  rw [← Category.assoc, h, Category.assoc]

theorem period (a : T.Root) : (B.root a).period = a.period := by
  unfold Root.period
  rw [B.root_char]
  exact minimalPeriod_of_semiconj (f := fun χ : Ch T.R.T => B.t.inv ≫ χ)
    (fun _ _ => (cancel_epi B.t.inv).mp) B.pull_twist a.α

theorem root_sum (a : T.Root) : (B.root a).rootSum = B.t.inv ≫ a.rootSum := by
  unfold Root.rootSum
  rw [B.period, B.root_char, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, B.pull_twist]

theorem projected (a : T.Root) : (B.root a).projected = a.projected ≫ B.e.hom := by
  unfold Root.projected
  rw [← Category.assoc, B.root_dual, Category.assoc, ← B.norm]
  simp only [Category.assoc]

theorem exists_orbit (a : T.OrbitRoot) : ∃ b : S.OrbitRoot, b.toRoot = B.root a.toRoot := by
  obtain ⟨p,hp,_⟩ := ((orbits S).2.1 (B.root a.toRoot)).2.2
  exact ⟨⟨_, p.1,p.2,hp⟩, rfl⟩

def orbit (a : T.OrbitRoot) : S.OrbitRoot := (B.exists_orbit a).choose

theorem orbit_root (a : T.OrbitRoot) : (B.orbit a).toRoot = B.root a.toRoot :=
  (B.exists_orbit a).choose_spec

theorem orbit_norm (a : T.OrbitRoot) : (B.orbit a).normRoot = B.e.inv ≫ a.normRoot := by
  apply S.norm_comp_injective
  have h : geomTorusMap S.norm ≫ (B.orbit a).normRoot = (B.orbit a).toRoot.rootSum :=
    (B.orbit a).norms.1
  have h' : geomTorusMap T.norm ≫ a.normRoot = a.toRoot.rootSum := a.norms.1
  have hn : geomTorusMap S.norm ≫ B.e.inv = B.t.inv ≫ geomTorusMap T.norm := B.symm.norm
  change geomTorusMap S.norm ≫ (B.orbit a).normRoot = geomTorusMap S.norm ≫ B.e.inv ≫ a.normRoot
  rw [h, B.orbit_root, B.root_sum, ← Category.assoc, hn, Category.assoc, h']

theorem orbit_coroot (a : T.OrbitRoot) : (B.orbit a).normCoroot = B.move a.normCoroot := by
  apply push_injective S
  rw [B.move_push, push_normCoroot, push_normCoroot, B.orbit_root, B.projected, B.period,
    Preadditive.nsmul_comp]

theorem orbit_pair (a : T.OrbitRoot) : (B.orbit a).endoPair =
    (B.e.inv ≫ a.endoPair.1, a.endoPair.2 ≫ B.e.hom) := by
  classical
  unfold OrbitRoot.endoPair
  dsimp only
  rw [B.orbit_root, B.orbit_norm, B.projected, Preadditive.comp_nsmul]
  simp only [Root.scale, B.short]

theorem map_pair (κ : T.DualPoint) (κ' : S.DualPoint)
    (hκ : ∀ ν, κ.val (ofAdd ν) = κ'.val (ofAdd (B.move ν)))
    (p : Ch T.coinv × X T.coinv) (hp : p ∈ T.endoPairs κ) :
    (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ S.endoPairs κ' := by
  classical
  obtain ⟨a,ha,rfl⟩ := hp
  refine ⟨B.orbit a, ?_, B.orbit_pair a⟩
  unfold OrbitRoot.value
  rw [B.orbit_coroot, ← hκ, B.orbit_root]
  simpa only [OrbitRoot.value, Root.sign, B.long] using ha

theorem endoPairs (κ : T.DualPoint) (κ' : S.DualPoint)
    (hκ : ∀ ν, κ.val (ofAdd ν) = κ'.val (ofAdd (B.move ν))) (p : Ch T.coinv × X T.coinv) :
    p ∈ T.endoPairs κ ↔ (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ S.endoPairs κ' := by
  refine ⟨B.map_pair κ κ' hκ p, fun h => ?_⟩
  have h' : ∀ ν, κ'.val (ofAdd ν) = κ.val (ofAdd (B.symm.move ν)) := by
    intro ν
    rw [hκ, show B.move (B.symm.move ν) = ν from B.symm.move_symm ν]
  simpa [symm] using B.symm.map_pair κ' κ h' _ h

end Langlands.Stabilization.TwistedElliptic.MarkedIndex.Frame
