import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsTwist

/-! # The orbit properties of an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L} (g : T.Geom)

theorem pairing_norm (ψ : Ch T.coinv) (y : Adelic.X T.R.T) :
    latticePairing (geometric T.coinv) ψ (y ≫ geomTorusMap T.norm) =
      latticePairing (geometric T.R.T) (geomTorusMap T.norm ≫ ψ) y := by
  rw [latticePairing_apply, latticePairing_apply, Category.assoc]

theorem Geom.scale_eq [CharZero F] (a : T.Root) : (a.scale : ℤ) = g.twist.scale (g.idx a) := by
  classical
  unfold Root.scale RootOrbit.Twist.scale
  by_cases h : a.Short
  · rw [ite_eq_left h, ite_eq_left ((g.short_iff a).mp h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((g.short_iff a).mpr h'))]
    rfl

include g in
theorem Geom.prePair_pairing [CharZero F] (a : T.OrbitRoot) :
    latticePairing (geometric T.Usc) a.prePair.1 a.prePair.2 = 2 := by
  change latticePairing (geometric T.Usc) (resCh a.α) (a.toRoot.scale • a.normCoroot) = 2
  rw [map_nsmul, pairing_resCh, g.Nc_eq a.toRoot a.norms, ← g.root_idx a.toRoot,
    ← g.toLinearMap_eq, nsmul_eq_mul]
  have h := g.twist.scale_mul_S (g.idx a.toRoot)
  rw [← g.scale_eq] at h
  exact h

include g in
theorem Geom.endoPair_pairing [CharZero F] (a : T.OrbitRoot) :
    latticePairing (geometric T.coinv) a.endoPair.1 a.endoPair.2 = 2 := by
  change latticePairing (geometric T.coinv) (a.toRoot.scale • a.normRoot)
    ((a.dual ≫ geomTorusMap T.R.r) ≫ geomTorusMap T.norm) = 2
  rw [map_nsmul, LinearMap.smul_apply, pairing_norm, a.norms.1, g.rootSum_eq,
    ← g.coroot_idx, ← g.toLinearMap_eq, g.twist.pairing_N_self, nsmul_eq_mul]
  have h := g.twist.scale_mul_S (g.idx a.toRoot)
  rw [← g.scale_eq] at h
  exact h

include g in
theorem Geom.orbitProperties [CharZero F] : T.OrbitProperties := by
  refine ⟨fun p hp => ?_, fun a => ?_, fun a => ⟨g.prePair_pairing a, g.endoPair_pairing a⟩⟩
  · rw [g.pairs_eq] at hp
    obtain ⟨j, rfl⟩ := hp
    obtain ⟨a, ha⟩ := g.exists_root j
    refine ⟨a, ?_, fun b hb => g.root_eq_of_idx ?_⟩
    · show (a.α, a.dual ≫ geomTorusMap T.R.r) = (g.P.root j, g.P.coroot j)
      rw [← ha, g.root_idx, g.coroot_idx]
    · rw [ha]
      exact g.idx_eq_iff.mpr (congrArg Prod.fst hb).symm
  · refine ⟨?_, ?_, ?_⟩
    · rw [g.period_eq]
      exact g.twist.per_pos _
    · rintro ⟨hs, hl⟩
      exact g.twist.not_long_of_S ((g.short_iff a).mp hs) ((g.long_iff a).mp hl)
    · obtain ⟨p, hp⟩ := g.exists_norms a
      exact ⟨p, hp, fun q hq => a.norms_unique hq hp⟩

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
