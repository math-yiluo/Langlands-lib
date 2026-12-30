import Langlands.Stabilization.TwistedElliptic.FixedCoverInput
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof
import Langlands.Stabilization.TwistedElliptic.PreservedPairCentre
import Langlands.Stabilization.TwistedElliptic.PinnedTwist
import Langlands.GroupScheme.Reductive.PinningGroupIsoTransport
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof

/-! # The fixed torus in the simply connected cover for a preserved Borel pair

The retraction and fundamental-weight arguments here follow the construction
in `EndoscopicTorusModelProof`. The ambient automorphism need only preserve a
Borel pair over the algebraic closure. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.FixedCover

open GroupScheme Endoscopy.SimultaneousTransfer


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem hom_ext_basis {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T.toGrp) {J : Type*} (b : Module.Basis J ℤ (characterLattice T))
    {f g : A ⟶ T} (h : ∀ i, f ≫ b i = g ≫ b i) : f = g := by
  have eq : (Preadditive.leftComp (Gm _) f).toIntLinearMap =
      (Preadditive.leftComp (Gm _) g).toIntLinearMap := b.ext h
  exact hT.hom_ext_of_characters fun χ => DFunLike.congr_fun eq χ

private theorem split_fixed_of_basis {H : GroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T.toGrp) (j : H ⟶ T.toGrp) (hj : IsClosedSubgroup j)
    (e : T ≅ T)
    (hfix : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T.X),
      x ∈ (SubgroupFunctor.range j).carrier U ↔
        x ≫ (CommGroupScheme.groupHom e.hom).hom.hom = x)
    {J : Type*} (b : Module.Basis J ℤ (characterLattice T))
    (hb : ∀ i, ∃ l, e.hom ≫ b i = b l) : IsSplitTorus H := by
  classical
  have := hT.isTorus.isRelativeTorus.isAffineHom
  have := hj.isAffineHom
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : Mono j := (Grp.forget _).mono_of_mono_map (f := j) ‹Mono j.hom.hom›
  let A : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { H with comm := isCommMonObj_of_mono j }
  let i : A ⟶ T := Additive.ofMul j
  have hi : i ≫ e.hom = i := by
    apply CommGroupScheme.hom_ext_points
    intro U x
    rw [comp_groupHom_comp]
    exact (hfix U (x ≫ j.hom.hom)).mp (SubgroupFunctor.mem_range.mpr ⟨x,rfl⟩)
  let res : J → characterLattice A := fun l => i ≫ b l
  let rep : Set.range res → J := fun a => Classical.choose a.property
  let proj : J → J := fun l => rep ⟨res l,l,rfl⟩
  have hproj (l : J) : res (proj l) = res l :=
    Classical.choose_spec (show res l ∈ Set.range res from ⟨l,rfl⟩)
  let P := b.constr ℤ (fun l => b (proj l))
  obtain ⟨r,hr⟩ := hT.exists_hom_of_characterMap P.toAddMonoidHom
  have hrb (l : J) : r ≫ b l = b (proj l) := by
    rw [hr]
    exact b.constr_basis ℤ _ l
  have hir : i ≫ r = i := by
    apply hom_ext_basis hT b
    intro l
    rw [Category.assoc, hrb]
    exact hproj l
  have hre : r ≫ e.hom = r := by
    apply hom_ext_basis hT b
    intro l
    obtain ⟨m,hm⟩ := hb l
    have hh : res m = res l := by
      dsimp only [res]
      rw [← hm, ← Category.assoc, hi]
    rw [Category.assoc, hm, hrb, hrb]
    exact congrArg b (congrArg rep (Subtype.ext hh))
  let R := CommGroupScheme.groupHom r
  have hle : SubgroupFunctor.range R ≤ SubgroupFunctor.range j := by
    intro U x hx
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hfix, Category.assoc, ← Grp.comp_hom_hom,
      show R ≫ CommGroupScheme.groupHom e.hom = R from congrArg CommGroupScheme.groupHom hre]
  have hjrep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance,rfl⟩
  apply hT.of_retract (hjrep.liftOfLE R hle) j
  rw [← cancel_mono j, Category.assoc, SubgroupFunctor.IsRepresentedBy.liftOfLE_comp,
    Category.id_comp]
  exact congrArg CommGroupScheme.groupHom hir

private theorem split_fixed_of_coroots {H C : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom C.X.hom] (p : SplitPinning C) (hc : IsSimplyConnected C)
    (j : H ⟶ p.torus.toGrp) (hj : IsClosedSubgroup j)
    (e : p.torus ≅ p.torus)
    (hfix : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ p.torus.X),
      x ∈ (SubgroupFunctor.range j).carrier U ↔
        x ≫ (CommGroupScheme.groupHom e.hom).hom.hom = x)
    (σ : Equiv.Perm p.base.support)
    (hs : ∀ l : p.base.support, p.rootDatum.coroot l ≫ e.hom = p.rootDatum.coroot (σ l)) :
    IsSplitTorus H := by
  have hspan := p.simpleCorootSpan_eq_top hc
  let b := RootDatum.fundamentalWeightBasis p.rootDatum p.base hspan
  apply split_fixed_of_basis p.isSplitTorus j hj e hfix b
  intro l
  refine ⟨σ.symm l, ?_⟩
  apply RootDatum.fundamentalWeightBasis_permutation p.rootDatum p.base hspan
    (Preadditive.leftComp (Gm _) e.hom).toIntLinearMap
    (Preadditive.rightComp (Gm _) e.inv).toIntLinearMap σ.symm
  · intro x y
    rw [p.isRootDatum.1, latticePairing_apply, latticePairing_apply]
    change gmEndEquiv F ((y ≫ e.inv) ≫ e.hom ≫ x) = gmEndEquiv F (y ≫ x)
    rw [Category.assoc, e.inv_hom_id_assoc]
  · intro i
    change p.rootDatum.coroot i ≫ e.inv = _
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id, hs,
      Equiv.apply_symm_apply]

/-- Choose pinning coordinates on the preserved torus. The inner factor
stabilizing the Borel pair acts trivially on the torus, so the given
automorphism permutes the simple coroots in these coordinates. -/
private theorem aligned [IsAlgClosed F] {G B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (α : G ≅ G)
    {b : B ⟶ G} {t : T.toGrp ⟶ G} (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ α.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ α.hom) = SubgroupFunctor.range t) :
    ∃ (p : SplitPinning G) (e : p.torus ≅ p.torus),
      SubgroupFunctor.range p.inclusion = SubgroupFunctor.range t ∧
      CommGroupScheme.groupHom e.hom ≫ p.inclusion = p.inclusion ≫ α.hom ∧
      ∃ σ : Equiv.Perm p.base.support, ∀ l : p.base.support,
        p.rootDatum.coroot l ≫ e.hom = p.rootDatum.coroot (σ l) := by
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨p⟩ := splitPinningExistence F G hG T (toriAreSplit_of_isSepClosed F _ hp.2.1.1) t hp.2.1
  obtain ⟨e,r,rfl⟩ := PinnedTwist.exists_pinned p α
  obtain ⟨x,φ,ψ,hx,hy⟩ := borelPairConjugacy F G _ _ _ _ _ _ b t p.isBorelPair_negativeBorelHom hp
  have hb' := PreservedPairCentre.conjugated_range e.groupIso r x φ hx
    e.range_negativeBorelHom_comp hb
  have ht' := PreservedPairCentre.conjugated_range e.groupIso r x (CommGroupScheme.groupIso ψ) hy
    (by rw [e.square]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso e.torusIso) _) ht
  have hd := PreservedPairCentre.pair_centralizes hG p.isBorelPair_negativeBorelHom _ _ hb' ht'
  let y := r * rationalPoints.mapEquiv e.groupIso x
  refine ⟨p.mapGroupIso (G.innerIso x),e.torusIso,?_,?_,e.indexEquiv.subtypeEquiv e.simple_iff,?_⟩
  · rw [SplitPinning.mapGroupIso_inclusion, hy]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso ψ) _
  · change CommGroupScheme.groupHom e.torusIso.hom ≫ p.inclusion ≫ (G.innerIso x).hom =
      (p.inclusion ≫ (G.innerIso x).hom) ≫ e.groupIso.hom ≫ (G.innerIso r).hom
    rw [Category.assoc p.inclusion, ← Category.assoc (G.innerIso x).hom, innerIso_hom_comp,
      Category.assoc e.groupIso.hom, ← innerIso_mul_hom, ← Category.assoc p.inclusion, e.square,
      Category.assoc]
    change _ = _ ≫ p.inclusion ≫ (G.innerIso y).hom
    conv_rhs => rw [← mul_inv_cancel_left x y, innerIso_mul_hom, ← Category.assoc p.inclusion, hd]
  · intro l
    exact e.coroot_eq l.val

section Cover

variable {G D C : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {d : D ⟶ G} {π : C ⟶ D} {hc : IsSimplyConnectedDerivedCover d π}
  {p : SplitPinning G} (q : p.DerivedCoverPinning d π hc)

private theorem cover_coroot (l : q.pinning.rootIndex) :
    CommGroupScheme.groupHom (q.pinning.rootDatum.coroot l) ≫ q.pinning.inclusion ≫ π ≫ d =
      CommGroupScheme.groupHom (p.rootDatum.coroot (q.indexEquiv l)) ≫ p.inclusion := by
  have eq : (p.derivedCoverChoice d π hc).scInclusion ≫ π ≫ d =
      CommGroupScheme.groupHom (p.derivedCoverChoice d π hc).scToTorus ≫ p.inclusion :=
    (p.derivedCoverChoice d π hc).scInclusion_comp
  rw [← q.inclusion_eq, Category.assoc, eq, ← q.coroot_eq l, ← Category.assoc,
    ← Category.assoc]
  rfl

set_option maxHeartbeats 2000000 in
private theorem permutes (α : G ≅ G) (e : p.torus ≅ p.torus)
    (he : CommGroupScheme.groupHom e.hom ≫ p.inclusion = p.inclusion ≫ α.hom)
    (τ : Equiv.Perm p.base.support)
    (ht : ∀ l : p.base.support, p.rootDatum.coroot l ≫ e.hom = p.rootDatum.coroot (τ l))
    (w : q.pinning.torus ≅ q.pinning.torus)
    (hw : CommGroupScheme.groupHom w.hom ≫ q.pinning.inclusion ≫ π ≫ d =
      q.pinning.inclusion ≫ π ≫ d ≫ α.hom) :
    ∃ σ : Equiv.Perm q.pinning.base.support, ∀ l : q.pinning.base.support,
      q.pinning.rootDatum.coroot l ≫ w.hom = q.pinning.rootDatum.coroot (σ l) := by
  let σ := q.simpleEquiv.trans (τ.trans q.simpleEquiv.symm)
  have hσ (l : q.pinning.base.support) :
      q.indexEquiv (σ l) = (τ (q.simpleEquiv l)).val :=
    congrArg Subtype.val (q.simpleEquiv.apply_symm_apply (τ (q.simpleEquiv l)))
  have : Mono q.pinning.inclusion.hom.hom := q.pinning.isMaximalTorus.2.1.mono_overHom
  have : Mono q.pinning.inclusion := (Grp.forget _).mono_of_mono_map
    (f := q.pinning.inclusion) ‹Mono q.pinning.inclusion.hom.hom›
  have : Mono d.hom.hom := hc.isDerivedSubgroup.isRepresentedBy.1
  have : Mono d := (Grp.forget _).mono_of_mono_map (f := d) ‹Mono d.hom.hom›
  refine ⟨σ,fun l => ?_⟩
  apply Additive.toMul.injective
  apply (cancel_mono q.pinning.inclusion).mp
  apply hc.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive
    isSplitTorus_gm.isConnectedReductive
  apply (cancel_mono d).mp
  let n := fun i => CommGroupScheme.groupHom (q.pinning.rootDatum.coroot i)
  change (((n l ≫ CommGroupScheme.groupHom w.hom) ≫ q.pinning.inclusion) ≫ π) ≫ d =
    ((n (σ l) ≫ q.pinning.inclusion) ≫ π) ≫ d
  simp only [Category.assoc, hw]
  rw [← Category.assoc π, ← Category.assoc q.pinning.inclusion, ← Category.assoc (n l)]
  unfold n
  rw [cover_coroot, cover_coroot, hσ, Category.assoc, ← he, ← Category.assoc,
    ← ht (q.simpleEquiv l)]
  rfl

private theorem preimage_iso {A : GroupScheme (Spec (CommRingCat.of F))} (a : A ⟶ C)
    (ha : IsClosedSubgroup a)
    (hpre : SubgroupFunctor.range a = (SubgroupFunctor.range p.inclusion).comap (π ≫ d)) :
    ∃ z : q.pinning.torus.toGrp ≅ A, z.hom ≫ a = q.pinning.inclusion := by
  have hq : (SubgroupFunctor.range a).IsRepresentedBy q.pinning.inclusion := by
    refine ⟨q.pinning.isMaximalTorus.2.1.mono_overHom,?_⟩
    rw [hpre, ← q.inclusion_eq]
    exact (SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso q.torusIso)
      (p.derivedCoverChoice d π hc).scInclusion).trans
        (range_subgroupIntersectionFst_eq_comap (π ≫ d) p.inclusion)
  have hr : (SubgroupFunctor.range a).IsRepresentedBy a := ⟨ha.mono_overHom,rfl⟩
  exact ⟨hq.isoOfIsRepresentedBy hr, hq.isoOfIsRepresentedBy_hom_comp hr⟩

end Cover

set_option maxHeartbeats 3000000 in
/-- Over an algebraically closed field, the fixed subgroup in the preimage
of a torus in a preserved Borel pair is split. -/
theorem split [IsAlgClosed F]
    {G D C A H B : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (α : G ≅ G) {b : B ⟶ G} {t : T.toGrp ⟶ G} (hp : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ α.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ α.hom) = SubgroupFunctor.range t)
    (a : A ⟶ C) (ha : IsClosedSubgroup a)
    (hpre : SubgroupFunctor.range a = (SubgroupFunctor.range t).comap (π ≫ d))
    (u : A ≅ A) (hu : u.hom ≫ a ≫ π ≫ d = a ≫ π ≫ d ≫ α.hom)
    (k : H ⟶ A) (hk : IsClosedSubgroup k)
    (hfix : SubgroupFunctor.range k = endomorphismFixedSubgroup u.hom) : IsSplitTorus H := by
  let := hc.isConnectedReductive.isAffineHom
  let hC := hc.isSimplyConnectedCover.isSimplyConnected
  let := hC.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨p,e,hr,he,τ,htau⟩ := aligned hc.isConnectedReductive α hp hb ht
  let q := p.derivedCoverPinning d π hc
  obtain ⟨z,hz⟩ := preimage_iso q a ha (by rw [hr,hpre])
  let w : q.pinning.torus ≅ q.pinning.torus :=
    CommGroupScheme.isoOfGroupIso (z ≪≫ u ≪≫ z.symm)
  have hw : CommGroupScheme.groupHom w.hom ≫ q.pinning.inclusion ≫ π ≫ d =
      q.pinning.inclusion ≫ π ≫ d ≫ α.hom := by
    rw [← hz]
    change (z.hom ≫ u.hom ≫ z.inv) ≫ (z.hom ≫ a) ≫ π ≫ d = _
    simp [Category.assoc, hu]
  obtain ⟨σ,hσ⟩ := permutes q α e he τ htau w hw
  refine split_fixed_of_coroots q.pinning hC (k ≫ z.symm.hom) (hk.comp_iso z.symm) w ?_ σ hσ
  intro U x
  rw [SubgroupFunctor.range_comp_iso k z.symm, SubgroupFunctor.mem_comap,
    hfix, mem_endomorphismFixedSubgroup]
  change (x ≫ z.hom.hom.hom) ≫ u.hom.hom.hom = x ≫ z.hom.hom.hom ↔
    x ≫ (z.hom ≫ u.hom ≫ z.inv).hom.hom = x
  conv_rhs => rw [← cancel_mono z.hom.hom.hom]
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
  simp

end Langlands.Stabilization.TwistedElliptic.TorusResolution.FixedCover

namespace Langlands.Stabilization.TwistedElliptic

/-- The fixed group in the covering torus is split over an algebraically closed field. -/
theorem fixedCoverTorus : FixedCoverTorusStatement.{u} := by
  intro F _ _ T G D C A H B d π hc α b t hp hb ht a ha hpre w hw k hk hfix
  exact TorusResolution.FixedCover.split hc α hp hb ht a ha hpre w hw k hk hfix

end Langlands.Stabilization.TwistedElliptic
