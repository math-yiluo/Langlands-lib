import Langlands.Stabilization.TwistedElliptic.MarkedCentralWeyl
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRealization
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport
import Langlands.Stabilization.TwistedElliptic.WeylComparisonPoints
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Rational.RootFactorPairTransport
import Langlands.Ngo.Endoscopy.CentralizerProof

/-! # Reflections of the stable centralizer on the marked torus -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Centralizer
open GroupScheme.GaloisPointComparison Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MarkedCentralWeyl

/-- For the identity twist, the full group represents the point centralizer. -/
private theorem full_represents {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (p : rationalPoints G) :
    (G.pointCentralizer p).IsRepresentedBy (full hG (Iso.refl G) p).hom := by
  have he : G.pointCentralizer p = endomorphismFixedSubgroup (adjointAt (Iso.refl G) p).hom := by
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
    rw [mem_pointCentralizer, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
      Grp.comp_hom_hom, Iso.refl_hom, Grp.id_hom_hom, Category.id_comp, comp_innerIso_hom,
      mul_inv_eq_iff_eq_mul]
    exact eq_comm
  rw [he]
  exact (full hG (Iso.refl G) p).represents

variable {F : Type u} [Field F] {L : QuasiSplitChart F}
local notation "F̄" => AlgebraicClosure F

private theorem value_one {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : Ch S) (s : rationalPoints (geometric S).toGrp) :
    GeometricRoot.value χ (geomEquiv S.toGrp s) = 1 ↔
      s ≫ (CommGroupScheme.groupHom χ).hom.hom = 1 := by
  have hs : rationalCoeffEquiv F̄ (geometric S).toGrp s = toUnit _ ≫ s := by
    change _ ≫ s = _
    exact congrArg (fun v => v ≫ s) (toUnit_unique _ _)
  rw [GeometricRoot.value, GeometricRoot.symm_geomEquiv]
  change Lie.characterValue χ (rationalCoeffEquiv F̄ (geometric S).toGrp s) = 1 ↔ _
  rw [hs]
  exact Ngo.DualCentralizer.value_eq_one s χ

section Realization

variable {T : EndoscopicTorus L} {κ : T.DualPoint} (H : T.Realization κ)
    {C : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} [IsAffineHom C.X.hom]

/-- On the common torus the roots are cut out by the point, and finite ambient
Weyl image forces agreement of the coroots for all the surviving roots. -/
private theorem pairs_eq (j : C ⟶ overClosure H.group) (t : (geometric T.coinv).toGrp ⟶ C)
    {J : Type u} {R : RootDatum J (characterLattice (geometric T.coinv))
      (cocharacterLattice (geometric T.coinv))}
    [IsAffineHom (overClosure H.group).X.hom] [Mono j.hom.hom]
    (hG : IsConnectedReductive (overClosure H.group)) (hi : IsMaximalTorus H.geomI)
    (s : rationalPoints (geometric T.coinv).toGrp)
    (hlie : ((overClosure H.group).pointCentralizer (s ≫ H.geomI.hom.hom)).lie F̄ =
      LinearMap.range (Lie.targetMapLinear j F̄))
    (hR : IsRootDatumOf t R) (ht : t ≫ j = H.geomI) :
    Set.range (fun a => (R.root a, R.coroot a)) =
      {p ∈ T.endoPairs κ | GeometricRoot.value p.1 (geomEquiv T.coinv.toGrp s) = 1} := by
  have := hG.smooth
  have : IsClosedImmersion H.geomI.hom.hom.left := hi.2.1
  have : Mono H.geomI.hom.hom.left := hi.2.1.mono
  have : Finite (weylImage H.geomI) :=
    splitTorusWeylImageFinite F̄ _ _ H.isSplitTorus H.geomI hi.2.1
  have hs := Ngo.DualCentralizer.root_support H.geomI s j t ht hlie
  rw [← hR.2.1] at hs
  rw [← H.roots]
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨K, _, P, hP, -⟩ := rootDatumExistence F̄ _ hG _ H.isSplitTorus H.geomI hi
    rw [← hP.2.1] at hs
    have ha : R.root a ∈ Set.range R.root := ⟨a, rfl⟩
    rw [hs] at ha
    obtain ⟨⟨b, hb⟩, hv⟩ := ha
    exact ⟨⟨K, inferInstance, P, hP, b, Prod.ext hb
      (hP.coroot_eq_of_comp_of_finite_weylImage H.geomI t j ht hR hb)⟩,
      (value_one _ s).mpr hv⟩
  · rintro _ ⟨⟨K, _, P, hP, b, rfl⟩, hv⟩
    have hb : P.root b ∈ Set.range R.root := by
      rw [hs, ← hP.2.1]
      exact ⟨⟨b, rfl⟩, (value_one _ s).mp hv⟩
    obtain ⟨a, ha⟩ := hb
    exact ⟨a, Prod.ext ha
      (hP.coroot_eq_of_comp_of_finite_weylImage H.geomI t j ht hR ha.symm).symm⟩

/-- Compare the action of the normalizer in a connected reductive subgroup
containing the marked torus with the reflections of its actual root datum. -/
private theorem action_eq (j : C ⟶ overClosure H.group) (t : (geometric T.coinv).toGrp ⟶ C)
    {J : Type u} {R : RootDatum J (characterLattice (geometric T.coinv))
      (cocharacterLattice (geometric T.coinv))}
    [Mono j.hom.hom] (hC : IsConnectedReductive C)
    (ht : t ≫ j = H.geomI) (hmax : IsMaximalTorus t) (hR : IsRootDatumOf t R)
    (W : Subgroup (MulAut T.Target))
    (hW : ∀ r, r ∈ W ↔ ∃ y : rationalPoints C,
      H.Acts (geomEquiv H.group (y ≫ j.hom.hom)) r) :
    W = GeometricRoot.weyl (S := T.coinv) (Set.range (fun a => (R.root a, R.coroot a))) := by
  have : IsClosedImmersion t.hom.hom.left := hmax.2.1
  apply le_antisymm
  · intro r hr
    obtain ⟨y, hy⟩ := (hW r).mp hr
    have hn := H.mem_normalizerPoints_of_acts hy
    rw [MulEquiv.symm_apply_apply, ← ht, mem_normalizerPoints_comp_iff] at hn
    let n : normalizerPoints t := ⟨y, hn⟩
    have hnW : weylAction t n ∈ weylImage t := ⟨n, rfl⟩
    rw [(weylGroup F̄ C hC _ H.isSplitTorus t hmax J R hR).1] at hnW
    obtain ⟨w, hw, hwn⟩ := hnW
    obtain ⟨τ, hτ, hτW⟩ := WeylPoints.exists_iso_of_mem_weylGroup R hR.1
      (GeometricRoot.weyl (S := T.coinv) (Set.range (fun a => (R.root a, R.coroot a))))
      (fun a => Subgroup.subset_closure ⟨(R.root a, R.coroot a), ⟨a, rfl⟩,
        T.reflects_reflection _ _⟩) hw
    have hστ : τ = normalizingAut t n :=
      WeylPoints.characterAut_injective H.isSplitTorus (hτ.trans hwn)
    have hσ : IsNormalizingPoint H.geomI (y ≫ j.hom.hom) τ := by
      rw [hστ, ← ht]
      exact (isNormalizingPoint_normalizingAut t n).comp j
    have : Mono H.i.hom.hom := H.maximal.2.1.mono_overHom
    have hrτ : r = WeylPoints.torusMulAut τ := by
      refine MulEquiv.ext fun a => ?_
      apply StableIndexCount.onPoints_injective H.i
      rw [WeylPoints.torusMulAut_apply, ← hy a]
      exact WeylPoints.conj_onPoints_of_isNormalizingPoint H.i _ τ hσ a
    rw [hrτ]
    exact hτW
  · apply (Subgroup.closure_le _).mpr
    rintro r ⟨_, ⟨a, rfl⟩, hr⟩
    obtain ⟨n, σ, hn, hσ⟩ := hR.2.2 a
    have hn' : IsNormalizingPoint H.geomI (n ≫ j.hom.hom) σ := ht ▸ hn.comp j
    refine (hW r).mpr ⟨n, fun x => ?_⟩
    rw [WeylPoints.conj_onPoints_of_isNormalizingPoint H.i _ σ hn', hr,
      WeylPoints.hom_eq_of_characterAut_eq_reflection H.isSplitTorus R hR.1 a σ hσ,
      EndoscopicTorus.Realization.atGeom_one_sub]

end Realization

variable [NumberField F] (A : EllipticEndoscopy L)

/-- The central factor of the stable centralizer can be dropped from every
conjugation witness. -/
private theorem mem_iff (c : A.I.T.Target) (p : rationalPoints (overClosure A.M.group))
    (hp : (geomEquiv A.M.group).symm (A.M.incl c) = p) (r : MulAut A.I.T.Target) :
    let C := full A.geomReductive (Iso.refl _) p
    let j := identityComponentι C.group ≫ C.hom
    r ∈ A.centralWeyl c ↔ ∃ y : rationalPoints (identityComponent C.group),
      A.H.Acts (geomEquiv A.M.group (y ≫ j.hom.hom)) r := by
  intro C j
  constructor
  · rintro ⟨x, hx, h⟩
    rw [A.mem_stableGroup_iff, hp, StableGroupTransport.stable_points_product] at hx
    obtain ⟨z, hz, d, hd, hzd⟩ := hx
    change d ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) at hd
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hd
    refine ⟨y, fun a => ?_⟩
    have hcomm (g : Geom A.M.group) : Commute (geomEquiv A.M.group z) g := by
      obtain ⟨v, rfl⟩ := (geomEquiv A.M.group).surjective g
      exact (commute_of_mem_center hz.1 v).map (geomEquiv A.M.group)
    have hx' : geomEquiv A.M.group z * geomEquiv A.M.group d = x := by
      rw [← map_mul, hzd, MulEquiv.apply_symm_apply]
    change geomEquiv A.M.group (y ≫ j.hom.hom) * A.M.incl a *
      (geomEquiv A.M.group (y ≫ j.hom.hom))⁻¹ = A.M.incl (r a)
    rw [hy, ← h a, ← hx', mul_inv_rev, mul_assoc (geomEquiv A.M.group z),
      ← mul_assoc, mul_assoc (geomEquiv A.M.group z), (hcomm _).eq, mul_inv_cancel_right]
  · rintro ⟨y, hy⟩
    refine ⟨geomEquiv A.M.group (y ≫ j.hom.hom), ?_, hy⟩
    rw [A.mem_stableGroup_iff, hp, MulEquiv.symm_apply_apply,
      StableGroupTransport.stable_points_product]
    refine ⟨1, Subgroup.one_mem _, y ≫ j.hom.hom, ?_, one_mul _⟩
    change y ≫ j.hom.hom ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _))
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩

set_option maxHeartbeats 600000 in
private theorem comparison (s : rationalPoints (geometric A.I.T.coinv).toGrp) :
    A.centralWeyl (geomEquiv A.I.T.coinv.toGrp s) = GeometricRoot.weyl
      {p ∈ A.I.T.endoPairs A.D.κ |
        GeometricRoot.value p.1 (geomEquiv A.I.T.coinv.toGrp s) = 1} := by
  have := A.M.reductive.smooth
  have := A.M.reductive.isAffineHom
  have := A.geomReductive.isAffineHom
  have hi : IsMaximalTorus A.H.geomI :=
    maximalTorusBaseChangeForward F F̄ A.M.group _ A.H.i A.H.maximal
  let p : rationalPoints (overClosure A.M.group) := s ≫ A.H.geomI.hom.hom
  have hp : (geomEquiv A.M.group).symm (A.M.incl (geomEquiv A.I.T.coinv.toGrp s)) = p := by
    exact (geomEquiv_symm_onPoints A.H.i (geomEquiv A.I.T.coinv.toGrp s)).trans
      (congrArg (rationalPoints.map _) ((geomEquiv A.I.T.coinv.toGrp).symm_apply_apply s))
  let C := full A.geomReductive (Iso.refl _) p
  have hr : ((overClosure A.M.group).pointCentralizer p).IsRepresentedBy C.hom :=
    full_represents A.geomReductive p
  obtain ⟨hs, ha, hC, t, ht⟩ := Ngo.DualCentralizer.structure_of_centralizer A.H.geomI s C.hom
    A.geomReductive hi A.H.isSplitTorus hr C.closed
  let j := identityComponentι C.group ≫ C.hom
  change t ≫ j = A.H.geomI at ht
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C.group).comp C.closed
  have : Mono j.hom.hom := hj.mono_overHom
  have := hC.isAffineHom
  have hmax : IsMaximalTorus t := IsMaximalTorus.of_comp hj (by rw [ht]; exact hi)
  obtain ⟨J, _, R, hR, -⟩ := rootDatumExistence F̄ _ hC _ A.H.isSplitTorus t hmax
  have : IsAffineHom (overClosure A.H.group).X.hom := A.geomReductive.isAffineHom
  have hpairs := pairs_eq A.H j t A.geomReductive hi s
    (hr.lie_eq_range_identityComponent F̄) hR ht
  exact (action_eq A.H j t hC ht hmax hR _ (mem_iff A _ p hp)).trans
    (congrArg (GeometricRoot.weyl (S := A.I.T.coinv)) hpairs)

end MarkedCentralWeyl

/-- The ordinary centralizer calculation on the marked endoscopic torus. -/
theorem markedCentralWeyl : MarkedCentralWeylStatement.{u} := by
  intro F _ _ L A c
  obtain ⟨s, rfl⟩ := (geomEquiv A.I.T.coinv.toGrp).surjective c
  exact MarkedCentralWeyl.comparison A s

end Langlands.Stabilization.TwistedElliptic
