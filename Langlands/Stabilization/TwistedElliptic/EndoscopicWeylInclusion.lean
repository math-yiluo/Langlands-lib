import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylOrbit

/-! # The endoscopic Weyl group inside the ambient Weyl group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable {T : EndoscopicTorus L}

/-- The pairing of an endoscopic root with its coroot is the scale factor times the pairing of
the orbit sum with the coroot. -/
theorem OrbitRoot.endoPair_pairing (b : T.OrbitRoot) :
    latticePairing (geometric T.coinv) b.endoPair.1 b.endoPair.2 =
      (b.toRoot.scale : ℤ) * latticePairing (geometric T.R.T) b.toRoot.rootSum
        (b.dual ≫ geomTorusMap T.R.r) := by
  change latticePairing (geometric T.coinv) (b.toRoot.scale • b.normRoot)
    b.toRoot.projected = _
  rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, ← b.norms.1, latticePairing_apply,
    latticePairing_apply]
  simp only [Root.projected, Category.assoc]

/-- The defining identity of an orbit root, with the orbit sum written out. -/
theorem OrbitRoot.scale_mul_latticePairing (hO : T.OrbitProperties) (a : T.OrbitRoot) :
    (a.toRoot.scale : ℤ) * latticePairing (geometric T.R.T)
      (∑ m ∈ Finset.range (Function.minimalPeriod
        (fun x : characterLattice (geometric T.R.T) => T.geomTwist.inv ≫ x) a.α),
        (fun x : characterLattice (geometric T.R.T) => T.geomTwist.inv ≫ x)^[m] a.α)
      (a.dual ≫ geomTorusMap T.R.r) = 2 :=
  (OrbitRoot.endoPair_pairing a).symm.trans (hO.2.2 a).2

/-- The norm intertwines the reflection of an endoscopic root with `1` minus the scaled orbit
sum composed with the coroot. -/
theorem OrbitRoot.norm_comp_reflection (a : T.OrbitRoot)
    (h : latticePairing (geometric T.coinv) a.endoPair.1 a.endoPair.2 = 2) :
    geomTorusMap T.norm ≫ (latticeReflectionIso a.endoPair.1 a.endoPair.2 h).hom =
      geomTorusMap T.norm - (a.toRoot.scale • a.toRoot.rootSum) ≫
        (a.dual ≫ geomTorusMap T.R.r) ≫ geomTorusMap T.norm := by
  rw [latticeReflectionIso_hom, Preadditive.comp_sub, Category.comp_id]
  congr 1
  have hn1 : geomTorusMap T.norm ≫ a.normRoot = a.toRoot.rootSum := a.norms.1
  change geomTorusMap T.norm ≫ (a.toRoot.scale • a.normRoot) ≫ a.toRoot.projected = _
  rw [← Category.assoc (geomTorusMap T.norm), Preadditive.comp_nsmul, hn1]
  simp only [Root.projected, Category.assoc]

section

variable [IsAffineHom ((GroupScheme.baseChange (toAlgebraicClosure F)).obj L.group).X.hom]

/-- The orbit sum of every geometric root pairs nontrivially with some cocharacter. -/
theorem exists_latticePairing_orbitSum_ne_zero (hO : T.OrbitProperties) {J : Type u}
    [hJ : Finite J] {P : RootDatum J (Ch T.R.T) (Adelic.X T.R.T)}
    (hP : IsRootDatumOf T.geomT P) (c : J) :
    ∃ v, latticePairing (geometric T.R.T)
      (∑ m ∈ Finset.range (Function.minimalPeriod
        (fun x : characterLattice (geometric T.R.T) => T.geomTwist.inv ≫ x) (P.root c)),
        (fun x : characterLattice (geometric T.R.T) => T.geomTwist.inv ≫ x)^[m]
          (P.root c)) v ≠ 0 := by
  obtain ⟨b, hb, -⟩ := hO.1 (P.root c, P.coroot c) ⟨J, hJ, P, hP, c, rfl⟩
  obtain ⟨p, hp, -⟩ := (hO.2.1 b).2.2
  have h2 := OrbitRoot.scale_mul_latticePairing hO ⟨b, p.1, p.2, hp⟩
  have hbα : b.α = P.root c := congrArg Prod.fst hb
  refine ⟨b.dual ≫ geomTorusMap T.R.r, fun h0 => ?_⟩
  change (b.scale : ℤ) * latticePairing (geometric T.R.T)
      (∑ m ∈ Finset.range (Function.minimalPeriod
        (fun x : characterLattice (geometric T.R.T) => T.geomTwist.inv ≫ x) b.α),
        (fun x : characterLattice (geometric T.R.T) => T.geomTwist.inv ≫ x)^[m] b.α)
      (b.dual ≫ geomTorusMap T.R.r) = 2 at h2
  rw [hbα, h0, mul_zero] at h2
  exact absurd h2 (by decide)

end

theorem Root.scale_eq (a : T.Root) : a.scale = 1 ∨ a.scale = 2 := by
  unfold Root.scale
  split_ifs <;> simp

/-- The reflection of every endoscopic root lies in the image of the twist-fixed ambient Weyl
group. -/
theorem reflection_mem_weyl (hO : T.OrbitProperties) (a : T.OrbitRoot) :
    GeometricRoot.reflection a.endoPair (hO.2.2 a).2 ∈ T.weyl := by
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  have := hGb.isAffineHom
  have := hGb.smooth
  have hi := T.isClosedSubgroup.baseChange (toAlgebraicClosure F)
  have hci : IsClosedImmersion T.geomT.hom.hom.left := hi
  have : IsPreimmersion T.geomT.hom.hom.left := inferInstance
  have : Mono T.geomT.hom.hom.left := inferInstance
  have : Finite (weylImage T.geomT) :=
    splitTorusWeylImageFinite _ _ _ T.isSplitTorus _ hi
  obtain ⟨J, hJ, P, hP, a0, ha0⟩ := a.actual
  have hα : P.root a0 = a.α := congrArg Prod.fst ha0
  have hαv : P.coroot a0 = a.dual ≫ geomTorusMap T.R.r := congrArg Prod.snd ha0
  have h2 := OrbitRoot.scale_mul_latticePairing hO a
  rw [← hα, ← hαv] at h2
  obtain ⟨n, σ, hn, hθ, hσ⟩ := WeylFolding.exists_fold hP T.isSplitTorus T.geomTwist
    ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist) T.geomT_comp_geomTwist
    (exists_latticePairing_orbitSum_ne_zero hO hP) a0 (geomTorusMap T.norm)
    T.geomTwist_comp_norm a.toRoot.scale a.toRoot.scale_eq h2
  have hN : σ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm ≫
      (latticeReflectionIso a.endoPair.1 a.endoPair.2 (hO.2.2 a).2).hom := by
    rw [hσ, OrbitRoot.norm_comp_reflection, hα, hαv]
    rfl
  have hc := carries_of_isNormalizingPoint hn hθ hN
  rw [WeylPoints.torusMulAut_reflectionIso] at hc
  exact ⟨_, hc⟩

/-- The endoscopic Weyl group lies in the image of the twist-fixed ambient Weyl group. -/
theorem endoWeyl_le_weyl (hO : T.OrbitProperties) (κ : T.DualPoint) :
    T.endoWeyl κ ≤ T.weyl := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro r ⟨p, ⟨a, -, rfl⟩, hr⟩
  have e : r = GeometricRoot.reflection a.endoPair (hO.2.2 a).2 :=
    MulEquiv.ext fun x => (hr x).trans (GeometricRoot.reflection_apply _ _ x).symm
  rw [e]
  exact reflection_mem_weyl hO a

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
