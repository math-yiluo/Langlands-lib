import Langlands.Stabilization.TwistedElliptic.SignedWeylKernel

/-! # A folded reflection on both the fixed and the coinvariant torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace EndoscopicTorus

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
  {T : EndoscopicTorus L} (d : T.Geom)

/-- The sum of rank one operators over an orbit. -/
def Geom.orbitOperator (a : d.J) : GeometricRoot.geometric T.R.T ⟶ GeometricRoot.geometric T.R.T :=
  ∑ m ∈ Finset.range (d.twist.per a), d.P.root ((d.σ ^ m) a) ≫ d.P.coroot ((d.σ ^ m) a)

omit [CharZero F] in
theorem Geom.orbitOperator_commutes (a : d.J) :
    T.geomTwist.hom ≫ d.orbitOperator a = d.orbitOperator a ≫ T.geomTwist.hom := by
  have hp : (d.σ ^ d.twist.per a) a = a := d.twist.pow_per a
  have h := WeylFolding.comp_sum_orbit T.geomTwist (d.twist.per a) (d.P.root a)
    (d.P.coroot a) (by rw [geomTwist_inv, d.twistCh_iterate, hp])
    (by rw [geomTwist_hom, d.coroot_iterate, hp])
  simp only [geomTwist_inv, geomTwist_hom, d.twistCh_iterate, d.coroot_iterate] at h
  exact h

omit [CharZero F] in
/-- The orbit of `cc a` consists of mutually orthogonal roots. When `a` has
adjacent translates, `cc a` adds its unique adjacent translate. -/
theorem Geom.orthogonal_representative (a : d.J) :
    ∃ (n : rationalPoints (overClosure L.group)) (σ : GeometricRoot.geometric T.R.T ≅ GeometricRoot.geometric T.R.T),
      IsNormalizingPoint T.geomT n σ ∧ σ.hom = 𝟙 _ - d.orbitOperator (d.twist.cc a) := by
  let := isAffineHom_overClosure (L := L)
  let b := d.twist.cc a
  apply WeylFolding.exists_isNormalizingPoint_one_sub_sum d.isRootDatum T.isSplitTorus
    (d.twist.per b) (fun m => (d.P.root ((d.twist.σ ^ m) b), d.P.coroot ((d.twist.σ ^ m) b)))
  · exact fun _ _ => ⟨_, rfl, rfl⟩
  · intro i j hij hj
    dsimp only
    rw [← d.toLinearMap_eq]
    exact d.twist.S_two_orth' b (d.twist.S_cc a) j i (d.twist.pow_ne_pow b hij hj)

theorem Geom.orbitOperator_norm (a : d.J) :
    d.orbitOperator (d.twist.cc a) ≫ geomTorusMap T.norm =
      geomTorusMap T.norm ≫ (d.orbitOf a).endoPair.1 ≫ (d.orbitOf a).endoPair.2 := by
  have hπ : ∀ y, toCoinvX (T := T) (d.twist.θ' y) = toCoinvX (T := T) y := by
    intro y
    change (y ≫ geomTorusMap T.twistT.hom) ≫ geomTorusMap T.norm = y ≫ geomTorusMap T.norm
    rw [Category.assoc, ← geomTorusMap_comp, T.twist_norm]
  have h (m : ℕ) :
      d.P.coroot ((d.σ ^ m) (d.twist.cc a)) ≫ geomTorusMap T.norm =
        d.twist.scale a • toCoinvX (d.P.coroot a) := by
    change toCoinvX (d.P.coroot ((d.twist.σ ^ m) (d.twist.cc a))) = _
    rw [d.twist.coroot_pow, d.twist.map_pow_θ' _ hπ, d.twist.map_coroot_cc _ hπ]
  rw [d.endoPair_orbitOf]
  dsimp only
  rw [← Category.assoc, Preadditive.comp_zsmul, d.norm_normsOf, Preadditive.zsmul_comp,
    ← d.twist.N_cc a, RootOrbit.Twist.N, Preadditive.sum_comp, Geom.orbitOperator,
    Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Category.assoc, h, Preadditive.comp_zsmul]
  rfl

theorem Geom.orbitOperator_fixed (a : d.J) :
    T.fixedMap ≫ d.orbitOperator (d.twist.cc a) =
      (d.orbitOf a).prePair.1 ≫ toTorusX (d.orbitOf a).prePair.2 := by
  have h (m : ℕ) : T.fixedMap ≫ d.P.root ((d.σ ^ m) (d.twist.cc a)) =
      d.twist.scale a • resChLin (d.P.root a) := by
    rw [fixedMap, Category.assoc]
    change resCh (d.P.root ((d.σ ^ m) (d.twist.cc a))) = d.twist.scale a • resCh (d.P.root a)
    rw [d.resCh_pow, RootOrbit.Twist.cc, RootOrbit.Twist.scale]
    split_ifs with hs
    · rw [d.resCh_c a hs, two_smul]
    · rw [one_smul]
  rw [d.prePair_orbitOf]
  dsimp only
  rw [map_zsmul, d.toTorusX_normsOf, ← d.twist.Nc_cc a, Preadditive.comp_zsmul,
    RootOrbit.Twist.Nc, Preadditive.comp_sum, Geom.orbitOperator, Preadditive.comp_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Category.assoc, h, Preadditive.zsmul_comp]
  rfl

/-- The same ambient element realizes the endoscopic reflection on the quotient
and the restricted reflection on the fixed cover torus. -/
theorem folded_representative (a : T.OrbitRoot) {r : MulAut T.Target}
    (hr : T.Reflects a.endoPair r) :
    ∃ m : rationalPoints (overClosure L.group), T.Carries T (geomEquiv L.group m) r ∧
      T.fixedInclusion ≫ ((overClosure L.group).innerIso m).hom =
        CommGroupScheme.groupHom (T.fixedMap - a.prePair.1 ≫ toTorusX a.prePair.2) ≫
          T.geomT := by
  obtain ⟨d⟩ := T.nonempty_geom
  let i := d.idx a.toRoot
  have hi : d.orbitOf i = a := d.orbitOf_idx a
  obtain ⟨m, σ, hm, hσ⟩ := d.orthogonal_representative i
  refine ⟨m, ?_, ?_⟩
  · have hθ : σ.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ σ.hom := by
      rw [hσ, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, d.orbitOperator_commutes]
    have h₂ := d.endoPair_pairing a
    have hN : σ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm ≫
        (latticeReflectionIso a.endoPair.1 a.endoPair.2 h₂).hom := by
      rw [hσ, Preadditive.sub_comp, Category.id_comp, d.orbitOperator_norm, hi,
        latticeReflectionIso_hom, Preadditive.comp_sub, Category.comp_id]
    have hc := carries_of_isNormalizingPoint hm hθ hN
    rw [WeylPoints.torusMulAut_reflectionIso] at hc
    have he : r = GeometricRoot.reflection a.endoPair h₂ :=
      MulEquiv.ext fun y => (hr y).trans (T.reflects_reflection _ h₂ y).symm
    rwa [he]
  · have h : T.fixedMap ≫ σ.hom = T.fixedMap - a.prePair.1 ≫ toTorusX a.prePair.2 := by
      rw [hσ, Preadditive.comp_sub, Category.comp_id, d.orbitOperator_fixed, hi]
    rw [fixedInclusion, Category.assoc, show T.geomT ≫ ((overClosure L.group).innerIso m).hom =
      CommGroupScheme.groupHom σ.hom ≫ T.geomT from hm, ← Category.assoc, ← h]
    rfl

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
