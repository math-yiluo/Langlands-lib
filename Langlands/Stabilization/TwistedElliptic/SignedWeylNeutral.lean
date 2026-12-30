import Langlands.Stabilization.TwistedElliptic.SignedWeylGeneration
import Langlands.Stabilization.TwistedElliptic.StableIdentityIsoProof
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof

/-! # The Weyl action factors through the neutral twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SignedWeyl

open GroupScheme GaloisH1 GeometricRoot Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
  (M : StableModel L q) {T : EndoscopicTorus L}

/-- Geometric inclusion of the neutral component of a stable model. -/
abbrev j : overClosure (identityComponent M.I) ⟶ overClosure L.group :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).map (identityComponentι M.I ≫ M.i)

/-- The point map into the ambient group. -/
abbrev φ : rationalPoints (overClosure (identityComponent M.I)) →* Geom L.group :=
  (geomEquiv L.group).toMonoidHom.comp (rationalPoints.map (j M))

theorem injective : Function.Injective (φ M) := by
  have hc := (IdentityComponent.isClosedSubgroup_identityComponentι M.I).comp M.closed
  have : Mono (j M).hom.hom := (hc.baseChange (toAlgebraicClosure F)).mono_overHom
  intro x y h
  exact (cancel_mono (j M).hom.hom).mp ((geomEquiv L.group).injective h)

theorem mem_I (x : rationalPoints (overClosure (identityComponent M.I))) : φ M x ∈ L.I q := by
  refine ⟨_, ⟨rationalPoints.map (M.identityGeometricIso.hom ≫ identityComponentι _) x, rfl⟩, ?_⟩
  apply congrArg (geomEquiv L.group)
  change (x ≫ (M.identityGeometricIso.hom ≫ identityComponentι _).hom.hom) ≫
    (L.stableInclusion q).hom.hom = x ≫ (j M).hom.hom
  rw [j, ← M.identityGeometricIso_hom_comp, Grp.comp_hom_hom, Grp.comp_hom_hom,
    Grp.comp_hom_hom, Category.assoc, Category.assoc]

/-- The neutral model and the full fixed group have the same identity component. -/
theorem exists_iso :
    ∃ E : overClosure (identityComponent M.I) ≅ identityComponent
      (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).group,
      E.hom ≫ identityComponentι _ ≫
        (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).hom = j M := by
  obtain ⟨e, he⟩ := exists_stableIdentityIso L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm q)
  refine ⟨M.identityGeometricIso ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]
  exact M.identityGeometricIso_hom_comp

/-- The central factor in a stable point has trivial action on the quotient. -/
theorem exists_neutral {x : Geom L.group} {w : MulAut T.Target}
    (hx : x ∈ L.I q) (hw : T.Carries T x w) : ∃ n, T.Carries T (φ M n) w := by
  let p := (geomEquiv L.group).symm q
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨z, hz, b, hb, rfl⟩ := (StableGroupTransport.stable_points_product
    L.reductiveClosure L.twistClosure p a).mp ha
  have hz' : geomEquiv L.group z ∈ T.incl.range := by
    apply (WeylPoints.mem_range_carrier_iff T.R.t _).mp
    have := L.quasiSplit.isConnectedReductive.smooth
    have := L.quasiSplit.isConnectedReductive.isAffineHom
    have hmax : IsMaximalTorus (T := GeometricRoot.geometric T.R.T) T.geomT :=
      (maximalTorusBaseChange F (AlgebraicClosure F) L.group T.R.T T.R.t T.R.maxT.1
        T.R.maxT.2.1).mp T.R.maxT
    apply StableGroupTorus.exists_of_commute L.reductiveClosure hmax
    intro s
    rw [(commute_of_mem_center hz.1 (rationalPoints.map T.geomT s)).eq, mul_inv_cancel_right]
  have hbw : T.Carries T (geomEquiv L.group b) w := by
    change T.Carries T (geomEquiv L.group (z * b)) w at hw
    rw [map_mul] at hw
    have h := hw.trans (EndoscopicTorus.carries_refl_of_mem_range hz').symm
    rw [inv_mul_cancel_left] at h
    exact h
  obtain ⟨E, he⟩ := exists_iso M
  change b ∈ (SubgroupFunctor.range (identityComponentι _ ≫
    (full L.reductiveClosure L.twistClosure p).hom)).carrier _ at hb
  rw [← SubgroupFunctor.range_iso_comp E, he] at hb
  obtain ⟨n, rfl⟩ := hb
  exact ⟨n, hbw⟩

/-- Actions of stable centralizer points form a subgroup. -/
def actions (T : EndoscopicTorus L) (q : Geom L.group) : Subgroup (MulAut T.Target) where
  carrier := {w | ∃ x ∈ L.I q, T.Carries T x w}
  one_mem' := ⟨1, (L.I q).one_mem, T.carries_one⟩
  mul_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    exact ⟨_, (L.I q).mul_mem hx hy, hb.trans ha⟩
  inv_mem' := by
    rintro a ⟨x, hx, ha⟩
    exact ⟨_, (L.I q).inv_mem hx, ha.symm⟩

end Langlands.Stabilization.TwistedElliptic.SignedWeyl
