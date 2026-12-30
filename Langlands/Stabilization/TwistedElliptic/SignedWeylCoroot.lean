import Langlands.Stabilization.TwistedElliptic.SignedWeylFolding
import Langlands.Stabilization.TwistedElliptic.StableCorootImageProof
import Langlands.GroupScheme.Rational.RootKernelTorus

/-! # Stable reflections with a prescribed ambient root -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace StableCoroot

variable {k : Type u} [Field k] {C D H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom H.X.hom] {π : C ⟶ D} {d : D ⟶ H}
  {A S : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A coroot of a given split pinning lifts through any compatible maximal
torus of the simply connected derived cover. -/
theorem lift_pinned (h : IsSimplyConnectedDerivedCover d π)
    {s : A.toGrp ⟶ C} (hs : IsMaximalTorus s) (p : SplitPinning H)
    (f : A ⟶ p.torus) (hf : s ≫ π ≫ d = CommGroupScheme.groupHom f ≫ p.inclusion)
    (i : p.rootIndex) : ∃ ν : cocharacterLattice A, ν ≫ f = p.rootDatum.coroot i := by
  have := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  let b := p.derivedCoverChoice d π h
  let l : A.toGrp ⟶ b.scTorus.toGrp := pullback.lift s (CommGroupScheme.groupHom f) hf
  have hl : l ≫ b.scInclusion = s := pullback.lift_fst _ _ _
  have hl' : l ≫ CommGroupScheme.groupHom b.scToTorus = CommGroupScheme.groupHom f :=
    pullback.lift_snd _ _ _
  let : IsIso l := hs.2.2 _ b.scInclusion l b.scPreimage_isTorus
    (isClosedSubgroup_subgroupIntersectionFst _ p.isMaximalTorus.2.1) hl
  let e : A ≅ b.scTorus := CommGroupScheme.isoOfGroupIso (asIso l)
  have he : e.hom ≫ b.scToTorus = f := Additive.ofMul.injective hl'
  obtain ⟨q⟩ := p.nonempty_derivedCoverPinning d π h
  obtain ⟨r, rfl⟩ := q.indexEquiv.surjective i
  refine ⟨q.pinning.rootDatum.coroot r ≫ q.torusIso.hom ≫ e.inv, ?_⟩
  rw [← he, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact q.coroot_eq r

theorem lift_coroot (h : IsSimplyConnectedDerivedCover d π)
    {s : A.toGrp ⟶ C} (hs : IsMaximalTorus s)
    {i : S.toGrp ⟶ H} (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    (f : A ⟶ S) (hf : s ≫ π ≫ d = CommGroupScheme.groupHom f ≫ i)
    {J : Type u} [Finite J] {P : RootDatum J (characterLattice S) (cocharacterLattice S)}
    (hP : IsRootDatumOf i P) (hred : P.IsReduced) (a : J) :
    ∃ ν : cocharacterLattice A, ν ≫ f = P.coroot a := by
  let B := Langlands.LinearAlgebra.RootDatumBase.base P
  let p : SplitPinning H :=
    { isConnectedReductive := h.isConnectedReductive
      torus := S
      inclusion := i
      isSplitTorus := hS
      isMaximalTorus := hi
      rootIndex := J
      finiteRootIndex := inferInstance
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := B
      pinning := RootPinning.ofSplitMaximalTorus h.isConnectedReductive hS i hi P hP B }
  exact lift_pinned h hs p f hf a

end StableCoroot

namespace EndoscopicTorus

section

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
  {T : EndoscopicTorus L} (d : T.Geom)

/-- Retain the specified root in the coroot length argument. Pairing two
distinguishes between the norm coroot and twice the norm coroot. -/
theorem Geom.exact_coroot (a : T.OrbitRoot) (v : Adelic.X T.Usc)
    (ha : d.P.toLinearMap a.α (toTorusX v) = 2)
    (hc : HomConjugate (CommGroupScheme.groupHom (toTorusX a.normCoroot) ≫ T.geomT)
      (CommGroupScheme.groupHom (toTorusX a.normCoroot -
        d.twist.S (d.idx a.toRoot) • toTorusX v) ≫ T.geomT)) :
    v = a.prePair.2 := by
  let := isAffineHom_overClosure (L := L)
  let i := d.idx a.toRoot
  have hα : d.P.root i = a.α := d.root_idx a.toRoot
  have hn : toTorusX a.normCoroot = d.twist.Nc i := d.Nc_eq a.toRoot a.norms
  rw [hn] at hc
  rw [← hα] at ha
  have hl := StableCoroot.length_eq L.reductiveClosure T.geom_maximal T.geom_split d.isRootDatum hc
  apply toTorusX_injective
  change toTorusX v = toTorusX (a.toRoot.scale • a.normCoroot)
  rw [← natCast_zsmul, d.scale_eq, map_zsmul, hn]
  rcases d.twist.coroot_of_length i (toTorusX v) (MarkedIndex.mem_span d v)
      (MarkedIndex.Frame.fixed v) ha hl with hv | ⟨hs, hv⟩
  · rw [hv] at ha
    have hs : d.twist.S i = 2 := ha
    rw [RootOrbit.Twist.scale, ite_eq_right (show d.twist.S i ≠ 1 by omega), one_smul, hv]
  · rw [RootOrbit.Twist.scale, ite_eq_left hs, two_smul, hv]

end

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {T : EndoscopicTorus L}
  {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
  {S : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
  {i : S.toGrp ⟶ H} (j : H ⟶ overClosure L.group)
  (e : S ⟶ GeometricRoot.geometric T.R.T) (w : GeometricRoot.geometric T.Usc ⟶ S)
  (he : i ≫ j = CommGroupScheme.groupHom e ≫ T.geomT) (hw : w ≫ e = T.fixedMap)

include he hw in
/-- If a stable root restricts from `a` and its coroot comes from `v`,
then `v` is the prescribed scaled orbit sum. -/
theorem prescribed_coroot (a : T.OrbitRoot)
    {α : characterLattice S} {y : cocharacterLattice S} {h₂ : latticePairing S α y = 2}
    {n : rationalPoints H} (hn : IsNormalizingPoint i n (latticeReflectionIso α y h₂))
    (hα : e ≫ a.α = α) (v : Adelic.X T.Usc) (hy : v ≫ w = y) :
    v = a.prePair.2 := by
  obtain ⟨d⟩ := T.nonempty_geom
  have hp (x : cocharacterLattice S) :
      d.P.toLinearMap a.α (x ≫ e) = latticePairing S α x := by
    rw [d.toLinearMap_eq, latticePairing_apply, Category.assoc, hα, latticePairing_apply]
  have hu (z : Adelic.X T.Usc) : (z ≫ w) ≫ e = toTorusX z := by
    rw [Category.assoc, hw]
    rfl
  have hv : y ≫ e = toTorusX v := by rw [← hy, hu]
  have hN : latticePairing S α (a.normCoroot ≫ w) = d.twist.S (d.idx a.toRoot) := by
    rw [← hp, hu, ← d.root_idx a.toRoot]
    change d.P.toLinearMap _ (a.normCoroot ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r) = _
    rw [d.Nc_eq a.toRoot a.norms]
    rfl
  apply d.exact_coroot
  · rw [← hv, hp, h₂]
  · have hc := StableCoroot.reflect j e he hn (a.normCoroot ≫ w)
    rw [hu, hN, hv] at hc
    exact hc

include he hw in
/-- The image of a stable normalizing point realizing a root reflection
acts on the conorm by the corresponding endoscopic reflection. -/
theorem carries_of_stable_reflection (a : T.OrbitRoot)
    {α : characterLattice S} {y : cocharacterLattice S} {h₂ : latticePairing S α y = 2}
    {n : rationalPoints H} (hn : IsNormalizingPoint i n (latticeReflectionIso α y h₂))
    (hα : e ≫ a.α = α) (hy : a.prePair.2 ≫ w = y)
    {r : MulAut T.Target} (hr : T.Reflects a.endoPair r) :
    T.Carries T (geomEquiv L.group (rationalPoints.map j n)) r := by
  obtain ⟨m, hm, hm'⟩ := folded_representative a hr
  apply T.carries_of_agreement hm
  rw [hm']
  let σ := latticeReflectionIso α y h₂
  have ha : w ≫ α = a.prePair.1 := by
    rw [← hα, ← Category.assoc, hw, fixedMap, Category.assoc]
    rfl
  have hv : y ≫ e = toTorusX a.prePair.2 := by
    rw [← hy, Category.assoc, hw]
    rfl
  have hσ : w ≫ σ.hom ≫ e = T.fixedMap - a.prePair.1 ≫ toTorusX a.prePair.2 := by
    unfold σ
    rw [latticeReflectionIso_hom, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      hw, Category.assoc, ← Category.assoc w α, ha, hv]
  have h₁ : T.fixedInclusion = CommGroupScheme.groupHom w ≫ i ≫ j := by
    rw [he, ← Category.assoc, fixedInclusion, ← hw]
    rfl
  have h₂' : (i ≫ j) ≫ ((overClosure L.group).innerIso (rationalPoints.map j n)).hom =
      CommGroupScheme.groupHom σ.hom ≫ i ≫ j := hn.comp j
  rw [h₁, Category.assoc, h₂', he, ← hσ, ← Category.assoc, ← Category.assoc]
  rfl

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
