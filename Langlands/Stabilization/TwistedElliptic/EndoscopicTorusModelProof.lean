import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModel
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof
import Langlands.GroupScheme.SubgroupFunctor.CentralizerBaseChange
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Torus.RetractionKernel
import Langlands.GroupScheme.Rational.SimpleCorootCoordinates
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots
import Langlands.GroupScheme.Derived.CentralIntersectionReduction
import Langlands.Stabilization.TwistedElliptic.TorusClosedQuotientProof
import Langlands.Stabilization.TwistedElliptic.DerivedCoverLiftProof
import Langlands.Stabilization.TwistedElliptic.DerivedCoverMaximalTorusComapProof
import Langlands.GroupScheme.SimplyConnected.CommutativeDerivedCoverConstruction
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.Lie.SchematicImage
import Langlands.GroupScheme.Torus.ImageProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct
import Langlands.GroupScheme.Torus.UnipotentHomNonsplit
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.Rational.ReductiveSolvableTorus

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme GaloisH1 Endoscopy.SimultaneousTransfer
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace EndoscopicTorus

variable {F : Type u} [Field F] {L : QuasiSplitChart F}
variable {T : CommGroupScheme (Spec (CommRingCat.of F))}

private abbrev diffHom (e : T.toGrp ≅ T.toGrp) : T.toGrp ⟶ T.toGrp :=
  CommGroupScheme.groupHom (𝟙 T - (Additive.ofMul e.hom : T ⟶ T))

private theorem diffHom_apply (e : T.toGrp ≅ T.toGrp)
    {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ T.X) :
    x ≫ (diffHom e).hom.hom = x * (x ≫ e.hom.hom.hom)⁻¹ := by
  have h := congrArg Additive.toMul
    ((evalPoint x).map_sub (𝟙 T) (Additive.ofMul e.hom : T ⟶ T))
  refine h.trans ?_
  change (x ≫ 𝟙 T.X) / (x ≫ e.hom.hom.hom) = _
  rw [Category.comp_id, div_eq_mul_inv]

private theorem quotients (hT : IsTorus T.toGrp) (e : T.toGrp ≅ T.toGrp) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (v : T.toGrp ⟶ V.toGrp)
      (j : V.toGrp ⟶ T.toGrp) (C : CommGroupScheme (Spec (CommRingCat.of F)))
      (n : T.toGrp ⟶ C.toGrp),
      IsTorus V.toGrp ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι (diffHom e))) v ∧
      IsClosedSubgroup j ∧ (∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T.X),
        x ≫ v.hom.hom ≫ j.hom.hom = x * (x ≫ e.hom.hom.hom)⁻¹) ∧
      IsTorus C.toGrp ∧ RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) n := by
  let := hT.isRelativeTorus.isAffineHom
  let := hT.smooth
  let := hT.connectedSpace
  let d := diffHom e
  have hV := hT.isTorus_schematicImage d
  let V : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { SchematicImage.image d with comm := hV.isCommMonObj }
  let j : V.toGrp ⟶ T.toGrp := SchematicImage.inclusion d
  have hj : IsClosedImmersion j.hom.hom.left := inferInstanceAs
    (IsClosedImmersion (SchematicImage.inclusion d).hom.hom.left)
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  obtain ⟨C,n,hC,hn⟩ := torusClosedQuotient F T hT (SubgroupFunctor.range j)
    ⟨V.toGrp,j,⟨inferInstance,rfl⟩,hj⟩
  refine ⟨V, SchematicImage.projection d, j, C, n, hV,
    SchematicImage.isFppfQuotient_projection d, hj, ?_, hC, hn⟩
  intro U x
  rw [← Grp.comp_hom_hom, show SchematicImage.projection d ≫ j = d from
    SchematicImage.projection_inclusion d]
  exact diffHom_apply e x

private theorem reductive_subgroup {S : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth S.X.hom] [ConnectedSpace S.X.left]
    (hT : IsTorus T.toGrp) (i : S ⟶ T.toGrp) (hi : IsClosedSubgroup i) :
    IsConnectedReductive S := by
  let := hT.isRelativeTorus.isAffineHom
  refine ⟨inferInstance, hi.isAffineHom, inferInstance, ?_⟩
  let B := GroupScheme.baseChange (toAlgebraicClosure F)
  have hBK : IsTorus (B.obj T.toGrp) := hT.baseChange (K := AlgebraicClosure F)
  let := hBK.isRelativeTorus.isAffineHom
  have hiK := hi.baseChange (toAlgebraicClosure F)
  have : IsAffineHom (B.obj S).X.hom := hiK.isAffineHom
  have : IsClosedImmersion (B.map i).hom.hom.left := hiK
  have : Mono (B.map i).hom.hom := Over.mono_of_mono_left _
  intro U j hj _ _ hu _
  have : IsAffineHom U.X.hom := hj.isAffineHom
  have h : j = 0 := by
    apply hom_ext_points
    intro V x
    apply (cancel_mono (B.map i).hom.hom).mp
    rw [Category.assoc, ← Grp.comp_hom_hom, hu.hom_eq_zero_of_isTorus hBK (j ≫ B.map i),
      Category.assoc, ← Grp.comp_hom_hom, Limits.zero_comp]
  rw [h, SubgroupFunctor.range_zero]

private theorem restricts_of_range {S G : GroupScheme (Spec (CommRingCat.of F))}
    (i : S ⟶ G) (hi : IsClosedSubgroup i) (a : G ≅ G)
    (h : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i) :
    ∃ e : S ≅ S, e.hom ≫ i = i ≫ a.hom := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have h₁ : (SubgroupFunctor.range i).IsRepresentedBy (i ≫ a.hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, h⟩
  have h₂ : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance,rfl⟩
  exact ⟨h₁.isoOfIsRepresentedBy h₂, h₁.isoOfIsRepresentedBy_hom_comp h₂⟩

private theorem twist_on_torus {t : T.toGrp ⟶ L.group} (ht : L.Admissible t) :
    ∃ e : T.toGrp ≅ T.toGrp, e.hom ≫ t = t ≫ L.twist.hom := by
  obtain ⟨hm,P,hP⟩ := ht
  apply restricts_of_range t hm.2.1 L.twist
  have : IsClosedImmersion t.hom.hom.left := hm.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have : Mono (t ≫ L.twist.hom).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
  have := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  have := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  have := (fieldExtension_fpqc F (AlgebraicClosure F)).2.2
  apply SubgroupFunctor.range_eq_of_baseChange_eq (toAlgebraicClosure F)
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, Functor.map_comp,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hP, hP]
  have h := P.preservesTorus
  simp only [QuasiSplitChart.actionAt, Endoscopy.SimultaneousTransfer.adjointAt,
    Iso.trans_hom, map_one, innerIso_one_hom, Category.comp_id] at h
  exact h

private theorem restricts_to_preimage {A B P Q : GroupScheme (Spec (CommRingCat.of F))}
    (i : P ⟶ A) (j : Q ⟶ B) (hj : IsClosedSubgroup j) (f : B ⟶ A)
    (hpre : SubgroupFunctor.range j = (SubgroupFunctor.range i).comap f)
    (a : A ≅ A) (b : B ≅ B) (e : P ≅ P)
    (he : e.hom ≫ i = i ≫ a.hom) (hb : b.hom ≫ f = f ≫ a.hom) :
    ∃ d : Q ≅ Q, d.hom ≫ j = j ≫ b.hom := by
  apply restricts_of_range j hj b
  rw [SubgroupFunctor.range_comp_iso, hpre]
  have ha : (SubgroupFunctor.range i).comap a.inv = SubgroupFunctor.range i := by
    rw [← SubgroupFunctor.range_comp_iso, ← he, SubgroupFunctor.range_iso_comp]
  have hb' : b.inv ≫ f = f ≫ a.inv := by
    rw [← cancel_epi b.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hb]
    simp
  ext U x
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, Category.assoc,
    ← Grp.comp_hom_hom, hb', Grp.comp_hom_hom, ← Category.assoc,
    ← SubgroupFunctor.mem_comap, ha]
  rfl

private theorem mem_fixed (e : T.toGrp ≅ T.toGrp)
    {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ T.X) :
    x ∈ (SubgroupFunctor.range (kernelι (diffHom e))).carrier U ↔
      x ≫ e.hom.hom.hom = x := by
  rw [mem_range_kernelι_iff, diffHom_apply, mul_inv_eq_one, eq_comm]

private theorem mem_fixed_ambient {t : T.toGrp ⟶ L.group} (ht : IsClosedSubgroup t)
    (e : T.toGrp ≅ T.toGrp) (he : e.hom ≫ t = t ≫ L.twist.hom)
    (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ L.group.X) :
    x ∈ (SubgroupFunctor.range (kernelι (diffHom e) ≫ t)).carrier U ↔
      x ∈ (SubgroupFunctor.range t).carrier U ∧ x ≫ L.twist.hom.hom.hom = x := by
  have : IsClosedImmersion t.hom.hom.left := ht
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  constructor
  · intro hz
    obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp hz
    let y := z ≫ (kernelι (diffHom e)).hom.hom
    have hy : y ≫ e.hom.hom.hom = y := (mem_fixed e y).mp ⟨z,rfl⟩
    rw [Grp.comp_hom_hom, ← Category.assoc]
    refine ⟨⟨y,rfl⟩,?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, ← he, Grp.comp_hom_hom, ← Category.assoc]
    exact congrArg (· ≫ t.hom.hom) hy
  · rintro ⟨hx,hy⟩
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have h : y ≫ e.hom.hom.hom = y := by
      apply (cancel_mono t.hom.hom).mp
      rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc]
      exact hy
    obtain ⟨z,rfl⟩ := SubgroupFunctor.mem_range.mp ((mem_fixed e y).mpr h)
    exact SubgroupFunctor.mem_range.mpr ⟨z, by rw [Grp.comp_hom_hom, Category.assoc]⟩

set_option maxHeartbeats 2400000 in
private theorem centralizer_fixed {t : T.toGrp ⟶ L.group} (ht : L.Admissible t)
    {I : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ L.group)
    (hi : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ L.group.X),
      x ∈ (SubgroupFunctor.range i).carrier U ↔
        x ∈ (SubgroupFunctor.range t).carrier U ∧ x ≫ L.twist.hom.hom.hom = x) :
    SubgroupFunctor.range t = (SubgroupFunctor.range i).centralizer := by
  apply le_antisymm
  · have ht' := range_le_torusCentralizer t
    rw [torusCentralizer_eq_centralizer_range] at ht'
    exact fun U _ hx V a y hy => ht' U hx V a y ((hi V y).mp hy).1
  have : IsClosedImmersion t.hom.hom.left := ht.1.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have := (fieldExtension_fpqc F (AlgebraicClosure F)).1
  have := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
  have := (fieldExtension_fpqc F (AlgebraicClosure F)).2.2
  let b := toAlgebraicClosure F
  apply SubgroupFunctor.le_range_of_baseChange_le b t
  apply (SubgroupFunctor.centralizer_baseChange_le b _).trans
  obtain ⟨P,hP⟩ := ht.2
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨d,e,he⟩ := L.preservesSplitting
  have hα : adjointAt e.groupIso ((geomEquiv L.group).symm 1) = L.actionAt 1 := by
    rw [he]; rfl
  obtain ⟨χ,hχ,hcent⟩ := invariant_cocharacter d.pinning e ((geomEquiv L.group).symm 1) P.pair
    (by rw [hα]; exact P.preservesBorel) (by rw [hα]; exact P.preservesTorus)
  rw [hα] at hχ
  simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
    Category.comp_id] at hχ
  have hT : (SubgroupFunctor.range t).baseChange b = (SubgroupFunctor.range χ).centralizer := by
    rw [SubgroupFunctor.range_baseChange, hP, ← hcent, ← torusCentralizer_gm_eq_dynamicCentralizer,
      torusCentralizer_eq_centralizer_range]
  have hle : SubgroupFunctor.range χ ≤ (SubgroupFunctor.range i).baseChange b := by
    intro U x hx
    change baseChangePointsEquiv b L.group U x ∈ (SubgroupFunctor.range i).carrier _
    rw [hi]
    constructor
    · change x ∈ ((SubgroupFunctor.range t).baseChange b).carrier U
      rw [hT, ← torusCentralizer_eq_centralizer_range]
      exact range_le_torusCentralizer χ U hx
    · obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
      change χ ≫ (GroupScheme.baseChange b).map L.twist.hom = χ at hχ
      rw [← baseChangePointsEquiv_comp, Category.assoc, ← Grp.comp_hom_hom, hχ]
  rw [hT]
  exact fun U _ hx V a y hy => hx V a y (hle V hy)

private theorem comap_range {A B G : GroupScheme (Spec (CommRingCat.of F))}
    (i : A ⟶ B) (j : B ⟶ G) [Mono j.hom.hom] :
    (SubgroupFunctor.range (i ≫ j)).comap j = SubgroupFunctor.range i := by
  ext U x
  rw [SubgroupFunctor.mem_comap]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y, (cancel_mono j.hom.hom).mp
      (by rw [Category.assoc, ← Grp.comp_hom_hom, hy])⟩
  · intro hx
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y, by rw [Grp.comp_hom_hom, Category.assoc]⟩

private theorem toral_of_comm {A I G : GroupScheme (Spec (CommRingCat.of F))}
    [IsCommMonObj I.X] (i : I ⟶ G) (a : A ⟶ I) :
    toralCentralizer i a = SubgroupFunctor.range i := by
  refine le_antisymm (fun _ _ hx => hx.1) ?_
  intro U x hx
  refine ⟨hx,?_⟩
  intro V b z hz
  obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
  obtain ⟨w,rfl⟩ := SubgroupFunctor.mem_range.mp hz
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  exact (Commute.all (b ≫ y) (w ≫ a.hom.hom)).map (IsMonHom.monoidHom i.hom.hom V)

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

private theorem conjugator_range {H U V : GroupScheme (Spec (CommRingCat.of F))}
    (i : U ⟶ H) (j : V ⟶ H) (α : H ≅ H) (g : rationalPoints H)
    (hi : SubgroupFunctor.range (i ≫ α.hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ α.hom) = SubgroupFunctor.range j)
    (hg : SubgroupFunctor.range (i ≫ (H.innerIso g).hom) = SubgroupFunctor.range j) :
    rationalPoints.map α.hom g • SubgroupFunctor.range i = g • SubgroupFunctor.range i := by
  have he := SubgroupFunctor.range_comp_eq_of_range_eq _ _ α.hom hg
  rw [hj, Category.assoc, innerIso_hom_comp, ← Category.assoc,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi] at he
  rw [SubgroupFunctor.basePoint_smul_range, SubgroupFunctor.basePoint_smul_range, hg]
  exact he

set_option maxHeartbeats 2200000 in
private theorem torus_alignment [IsAlgClosed F]
    {H B : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (p : SplitPinning H) (θ : p.Iso p) {b : B ⟶ H} {t : T.toGrp ⟶ H}
    (h : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ θ.groupIso.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ θ.groupIso.hom) = SubgroupFunctor.range t) :
    ∃ v : H ≅ H, SubgroupFunctor.range (p.inclusion ≫ v.hom) = SubgroupFunctor.range t ∧
      p.inclusion ≫ v.hom ≫ θ.groupIso.hom = p.inclusion ≫ θ.groupIso.hom ≫ v.hom := by
  let := p.isConnectedReductive.smooth
  let := p.isConnectedReductive.connectedSpace
  let χ := p.positiveCorootGm
  let α := θ.groupIso
  have hχ : χ ≫ α.inv = χ := by
    rw [← show χ ≫ α.hom = χ from θ.positiveCorootGm_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, θ.positiveCorootGm_comp]
  have hz : Dynamic.centralizer χ = SubgroupFunctor.range p.inclusion :=
    (genericCentralizer F H p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) p.positiveCorootSum
      p.isGenericCocharacter_positiveCorootSum).trans
      (maximalTorusCentralizer F H p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
  let i := Dynamic.Affine.parabolicHom χ
  have hi := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hle : SubgroupFunctor.range p.inclusion ≤ Dynamic.parabolic χ :=
    hz.ge.trans (Dynamic.centralizer_le_parabolic _)
  have hB : IsBorelPair i p.inclusion := by
    refine ⟨?_,p.isMaximalTorus,_,hi.liftOfLE_comp _ hle⟩
    exact (regularCocharacterBorel F H p.isConnectedReductive p.torus p.inclusion
      p.isSplitTorus p.isMaximalTorus).1 p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum
        _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) hi
  have hBi : SubgroupFunctor.range (i ≫ α.hom) = SubgroupFunctor.range i := by
    rw [SubgroupFunctor.range_comp_iso, show SubgroupFunctor.range i = _ from hi.2]
    simpa only [Iso.symm_hom, hχ] using (Dynamic.parabolic_eq_comap_of_iso χ α.symm).symm
  have hTi : SubgroupFunctor.range (p.inclusion ≫ α.hom) = SubgroupFunctor.range p.inclusion := by
    rw [SubgroupFunctor.range_comp_iso, ← hz]
    simpa only [Iso.symm_hom, hχ] using (Dynamic.centralizer_eq_comap_of_iso χ α.symm).symm
  obtain ⟨g,e,f,he,hf⟩ := borelPairConjugacy F H _ _ _ _ _ _ _ _ hB h
  have hgB : SubgroupFunctor.range (i ≫ (H.innerIso g).hom) = SubgroupFunctor.range b := by
    rw [he, SubgroupFunctor.range_iso_comp]
  have hgT : SubgroupFunctor.range (p.inclusion ≫ (H.innerIso g).hom) = SubgroupFunctor.range t := by
    rw [hf]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso f) t
  let y := rationalPoints.map α.hom g
  have hy : g⁻¹ * y ∈ centralizerPoints p.inclusion := by
    have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have hij : SubgroupFunctor.range p.inclusion ≤ SubgroupFunctor.range i := by
      rw [show SubgroupFunctor.range i = _ from hi.2]
      exact hle
    apply (weylBorelSimplyTransitive F H _ _ p.isMaximalTorus _ _ hB.1 hij).2.2
    · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
        show y • _ = _ from conjugator_range _ _ α g hTi ht hgT, inv_smul_smul]
    · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul,
        show y • _ = _ from conjugator_range _ _ α g hBi hb hgB, inv_smul_smul]
  change p.inclusion ≫ (H.innerIso (g⁻¹ * y)).hom = p.inclusion at hy
  refine ⟨H.innerIso g,hgT,?_⟩
  rw [innerIso_hom_comp, ← Category.assoc, ← Category.assoc, θ.square,
    Category.assoc, Category.assoc]
  change _ ≫ p.inclusion ≫ (H.innerIso y).hom = _
  conv_lhs => rw [← mul_inv_cancel_left g y, innerIso_mul_hom,
    ← Category.assoc p.inclusion, hy]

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
private theorem permutes_coroots (θ : p.Iso p) (v : G ≅ G)
    (hv : p.inclusion ≫ v.hom ≫ θ.groupIso.hom = p.inclusion ≫ θ.groupIso.hom ≫ v.hom)
    (w c : C ≅ C) (hw : w.hom ≫ π ≫ d = (π ≫ d) ≫ v.hom)
    (hcl : c.hom ≫ π ≫ d = (π ≫ d) ≫ θ.groupIso.hom)
    (e : q.pinning.torus ≅ q.pinning.torus)
    (he : CommGroupScheme.groupHom e.hom ≫ q.pinning.inclusion ≫ w.hom =
      q.pinning.inclusion ≫ w.hom ≫ c.hom) :
    ∃ σ : Equiv.Perm q.pinning.base.support, ∀ l : q.pinning.base.support,
      q.pinning.rootDatum.coroot l ≫ e.hom = q.pinning.rootDatum.coroot (σ l) := by
  let τ := θ.indexEquiv.subtypeEquiv θ.simple_iff
  let σ := q.simpleEquiv.trans (τ.trans q.simpleEquiv.symm)
  have hσ (l : q.pinning.base.support) :
      q.indexEquiv (σ l) = θ.indexEquiv (q.indexEquiv l) :=
    congrArg Subtype.val (q.simpleEquiv.apply_symm_apply (τ (q.simpleEquiv l)))
  let j := q.pinning.inclusion ≫ w.hom
  have : IsClosedImmersion q.pinning.inclusion.hom.hom.left := q.pinning.isMaximalTorus.2.1
  have : Mono q.pinning.inclusion.hom.hom := Over.mono_of_mono_left _
  have : Mono j.hom.hom := by dsimp only [j]; rw [Grp.comp_hom_hom]; infer_instance
  have : Mono j := (Grp.forget _).mono_of_mono_map (f := j) ‹Mono j.hom.hom›
  have : IsClosedImmersion d.hom.hom.left := hc.isDerivedSubgroup.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have : Mono d := (Grp.forget _).mono_of_mono_map (f := d) ‹Mono d.hom.hom›
  let n := fun l => CommGroupScheme.groupHom (q.pinning.rootDatum.coroot l)
  have hn (l : q.pinning.rootIndex) :
      n l ≫ j ≫ π ≫ d =
        CommGroupScheme.groupHom (p.rootDatum.coroot (q.indexEquiv l)) ≫ p.inclusion ≫ v.hom := by
    dsimp only [j,n]
    rw [Category.assoc, hw, ← Category.assoc q.pinning.inclusion, ← Category.assoc,
      cover_coroot, Category.assoc]
  refine ⟨σ,?_⟩
  intro l
  apply Additive.toMul.injective
  apply (cancel_mono j).mp
  apply hc.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive
    isSplitTorus_gm.isConnectedReductive
  apply (cancel_mono d).mp
  change (((n l ≫ CommGroupScheme.groupHom e.hom) ≫ j) ≫ π) ≫ d =
    ((n (σ l) ≫ j) ≫ π) ≫ d
  have he' : CommGroupScheme.groupHom e.hom ≫ j = j ≫ c.hom := by
    rw [show j = q.pinning.inclusion ≫ w.hom from rfl, he, Category.assoc]
  rw [Category.assoc (n l), he', Category.assoc _ π, Category.assoc _ π,
    Category.assoc, Category.assoc j, hcl, ← Category.assoc j, ← Category.assoc (n l),
    hn, Category.assoc (n (σ l)), hn, hσ, Category.assoc, Category.assoc, hv,
    ← Category.assoc p.inclusion, θ.square, Category.assoc, ← Category.assoc]
  rw [← θ.coroot_eq]
  rfl

private theorem iso_of_preimage {A : GroupScheme (Spec (CommRingCat.of F))} (a : A ⟶ C)
    (ha : IsClosedSubgroup a) (v : G ≅ G) (w : C ≅ C)
    (hw : w.hom ≫ π ≫ d = (π ≫ d) ≫ v.hom)
    (hpre : SubgroupFunctor.range a =
      (SubgroupFunctor.range (p.inclusion ≫ v.hom)).comap (π ≫ d)) :
    ∃ z : q.pinning.torus.toGrp ≅ A, z.hom ≫ a = q.pinning.inclusion ≫ w.hom := by
  have : IsClosedImmersion a.hom.hom.left := ha
  have : Mono a.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion q.pinning.inclusion.hom.hom.left := q.pinning.isMaximalTorus.2.1
  have : Mono q.pinning.inclusion.hom.hom := Over.mono_of_mono_left _
  have hq : SubgroupFunctor.range q.pinning.inclusion =
      (SubgroupFunctor.range p.inclusion).comap (π ≫ d) := by
    rw [← q.inclusion_eq]
    exact (SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso q.torusIso)
      (p.derivedCoverChoice d π hc).scInclusion).trans
        (range_subgroupIntersectionFst_eq_comap (π ≫ d) p.inclusion)
  have hw' : w.inv ≫ π ≫ d = (π ≫ d) ≫ v.inv := by
    rw [← cancel_epi w.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hw]
    simp
  have h₁ : (SubgroupFunctor.range a).IsRepresentedBy (q.pinning.inclusion ≫ w.hom) := by
    refine ⟨by rw [Grp.comp_hom_hom]; infer_instance,?_⟩
    rw [SubgroupFunctor.range_comp_iso, hq, hpre, SubgroupFunctor.range_comp_iso]
    ext U x
    simp only [SubgroupFunctor.mem_comap, Category.assoc, ← Grp.comp_hom_hom, hw']
  have h₂ : (SubgroupFunctor.range a).IsRepresentedBy a := ⟨inferInstance,rfl⟩
  exact ⟨h₁.isoOfIsRepresentedBy h₂, h₁.isoOfIsRepresentedBy_hom_comp h₂⟩

end Cover

variable [CharZero F]

private theorem lift_twist {G D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π) (θ : G ≅ G) :
    ∃ e : C ≅ C, e.hom ≫ π ≫ d = (π ≫ d) ≫ θ.hom := by
  obtain ⟨a,ha⟩ := derivedCoverLift F G G D C D C d π d π hc hc θ.hom
  obtain ⟨b,hb⟩ := derivedCoverLift F G G D C D C d π d π hc hc θ.inv
  have hC := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsClosedImmersion d.hom.hom.left := hc.isDerivedSubgroup.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have inj : ∀ {f g : C ⟶ C}, f ≫ π ≫ d = g ≫ π ≫ d → f = g := by
    intro f g h
    apply hc.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive hC
    apply hom_ext_points
    intro U x
    apply (cancel_mono d.hom.hom).mp
    rw [Category.assoc, Category.assoc x, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      Category.assoc, Category.assoc g, h]
  refine ⟨⟨a,b,inj ?_,inj ?_⟩,by rw [ha, Category.assoc]⟩
  · rw [Category.assoc, hb, ← Category.assoc π, ← Category.assoc a, ha]
    simp
  · rw [Category.assoc, ha, ← Category.assoc π, ← Category.assoc b, hb]
    simp

private theorem split_fixed_of_preimage {G D C A H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (θ : p.Iso p) (v : G ≅ G)
    (hv : p.inclusion ≫ v.hom ≫ θ.groupIso.hom = p.inclusion ≫ θ.groupIso.hom ≫ v.hom)
    {d : D ⟶ G} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π) (c : C ≅ C)
    (hcl : c.hom ≫ π ≫ d = (π ≫ d) ≫ θ.groupIso.hom)
    (a : A ⟶ C) (ha : IsClosedSubgroup a)
    (hpre : SubgroupFunctor.range a =
      (SubgroupFunctor.range (p.inclusion ≫ v.hom)).comap (π ≫ d))
    (u : A ≅ A) (hu : u.hom ≫ a = a ≫ c.hom)
    (k : H ⟶ A) (hk : IsClosedSubgroup k)
    (hkfix : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ A.X),
      x ∈ (SubgroupFunctor.range k).carrier U ↔ x ≫ u.hom.hom.hom = x) :
    IsSplitTorus H := by
  obtain ⟨w,hw⟩ := lift_twist hc v
  have hC := hc.isSimplyConnectedCover.isSimplyConnected
  let := hC.isSemisimple.isConnectedReductive.isAffineHom
  let q := p.derivedCoverPinning d π hc
  obtain ⟨z,hz⟩ := iso_of_preimage q a ha v w hw hpre
  let e : q.pinning.torus ≅ q.pinning.torus :=
    CommGroupScheme.isoOfGroupIso (z ≪≫ u ≪≫ z.symm)
  have he : CommGroupScheme.groupHom e.hom ≫ q.pinning.inclusion ≫ w.hom =
      q.pinning.inclusion ≫ w.hom ≫ c.hom := by
    rw [← hz, ← Category.assoc q.pinning.inclusion, ← hz]
    change (z.hom ≫ u.hom ≫ z.inv) ≫ z.hom ≫ a = _
    simp [Category.assoc, hu]
  obtain ⟨σ,hσ⟩ := permutes_coroots q θ v hv w c hw hcl e he
  refine split_fixed_of_coroots q.pinning hC (k ≫ z.symm.hom) (hk.comp_iso z.symm) e ?_ σ hσ
  intro U x
  rw [SubgroupFunctor.range_comp_iso k z.symm, SubgroupFunctor.mem_comap, hkfix]
  change (x ≫ z.hom.hom.hom) ≫ u.hom.hom.hom = x ≫ z.hom.hom.hom ↔
    x ≫ (z.hom ≫ u.hom ≫ z.inv).hom.hom = x
  conv_rhs => rw [← cancel_mono z.hom.hom.hom]
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
  simp

open CategoryTheory.CartesianMonoidalCategory

set_option maxHeartbeats 3000000 in
private theorem assemble {t : T.toGrp ⟶ L.group} (ht : L.Admissible t)
    (e : T.toGrp ≅ T.toGrp) (he : e.hom ≫ t = t ≫ L.twist.hom)
    {D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ L.group} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (c : C ≅ C) (hcl : c.hom ≫ π ≫ d = (π ≫ d) ≫ L.twist.hom)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ C}
    (ha : IsMaximalTorus a)
    (hpre : SubgroupFunctor.range a = (SubgroupFunctor.range t).comap (π ≫ d))
    (u : A.toGrp ≅ A.toGrp) (hu : u.hom ≫ a = a ≫ c.hom)
    (hU : IsTorus (kernel (diffHom u))) :
    ∃ Y : EndoscopicTorus L, SubgroupFunctor.range Y.R.t = SubgroupFunctor.range t := by
  have hT := ht.1.1
  let := hT.isRelativeTorus.isAffineHom
  let := hT.smooth
  let := ha.1.isRelativeTorus.isAffineHom
  have : IsClosedImmersion t.hom.hom.left := ht.1.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  let I := kernel (diffHom e)
  let j : I ⟶ T.toGrp := kernelι (diffHom e)
  let i := j ≫ t
  have hj : IsClosedSubgroup j := kernelι_isClosedImmersion (diffHom e)
  have hi : IsClosedSubgroup i := hj.comp ht.1.2.1
  have : IsAffineHom I.X.hom := hj.isAffineHom
  have : LocallyOfFiniteType I.X.hom := hj.locallyOfFiniteType
  have : Smooth I.X.hom := affineCartierSmooth F I inferInstance inferInstance
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj I.X := isCommMonObj_of_mono j
  have hfix := mem_fixed_ambient ht.1.2.1 e he
  have hcent := centralizer_fixed ht i hfix
  let j₀ := identityComponentι I ≫ j
  have hj₀ : IsClosedSubgroup j₀ := (IdentityComponent.isClosedSubgroup_identityComponentι I).comp hj
  have : IsClosedImmersion j₀.hom.hom.left := hj₀
  have : Mono j₀.hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj (identityComponent I).X := isCommMonObj_of_mono j₀
  have hred := reductive_subgroup hT j₀ hj₀
  let Q := Grp.trivial (Over (Spec (CommRingCat.of F)))
  let dI : Q ⟶ identityComponent I := (commutativeDerivedCoverData _ hred).val
  have hcov : IsSimplyConnectedDerivedCover dI (𝟙 Q) :=
    (commutativeDerivedCoverData _ hred).property
  have hQ := hcov.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth Q.X.hom := hQ.smooth
  have : IsAffineHom Q.X.hom := hQ.isAffineHom
  obtain ⟨S,s,hs⟩ := maximalTorusExistence F Q
  have : IsClosedImmersion s.hom.hom.left := hs.2.1
  have : Mono s.hom.hom := Over.mono_of_mono_left _
  have htriv : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ S.toGrp.X), x = 1 :=
    fun _ _ => (cancel_mono s.hom.hom).mp (toUnit_unique _ _)
  have hS := toral_of_comm i (s ≫ 𝟙 Q ≫ dI ≫ identityComponentι I)
  have htrep : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨inferInstance, rfl⟩
  have hrle : SubgroupFunctor.range (a ≫ π ≫ d) ≤ SubgroupFunctor.range t := by
    intro U x hx
    obtain ⟨y,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ a.hom.hom ∈ (SubgroupFunctor.range a).carrier U :=
      SubgroupFunctor.mem_range.mpr ⟨y,rfl⟩
    rw [hpre, SubgroupFunctor.mem_comap] at hy
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let r := htrep.liftOfLE (a ≫ π ≫ d) hrle
  obtain ⟨V,v,m,N,n,hV,hv,hm,hvm,hN,hn⟩ := quotients hT e
  let R : TorusResolution i :=
    { closed := hi
      DI := Q, CI := Q, DG := D, CG := C
      dI := dI, πI := 𝟙 Q, dG := d, πG := π
      coverI := hcov, coverG := hc
      lift := 0
      square := by rw [hom_to_trivial_ext (𝟙 Q) 0, Limits.zero_comp, Limits.zero_comp]
      Ssc := S, s := s, maxSsc := hs
      T := T, t := t, maxT := ht.1
      contains := by rw [hS]; exact fun U x hx => ((hfix U x).mp hx).1
      centralizes := by rw [hS]; exact hcent
      Tsc := A, tsc := a, maxTsc := ha, preimage := hpre
      f := 0
      f_spec := by rw [Limits.zero_comp, Limits.comp_zero]
      r := r, r_spec := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
      V := V, torusV := hV, v := v
      quotient := by rw [hS, show i = j ≫ t from rfl, comap_range]; exact hv
      complex := by
        intro U x
        rw [htriv U x, ← Category.assoc, MonObj.one_comp, MonObj.one_comp] }
  let W : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { kernel (diffHom u) with comm := hU.isCommMonObj }
  let Y : EndoscopicTorus L :=
    { I := I, i := i, smooth := inferInstance, affine := inferInstance, R := R
      admissible := ht, fixed := hfix, toral := hS, trivial := htriv
      twistT := e, restricts := he, twistCover := c, lifts := hcl
      twistSc := u, restrictsSc := hu
      Usc := W, j := kernelι (diffHom u), torusUsc := hU
      closed := kernelι_isClosedImmersion (diffHom u)
      fixedSc := fun _ x => mem_fixed u x
      image := m, closedImage := hm, difference := hvm
      coinv := N, torusCoinv := hN, norm := n, quotient := hn }
  exact ⟨Y,rfl⟩

private theorem fixed_torus {t : T.toGrp ⟶ L.group} (ht : L.Admissible t)
    {D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ L.group} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (c : C ≅ C) (hcl : c.hom ≫ π ≫ d = (π ≫ d) ≫ L.twist.hom)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ C}
    (ha : IsMaximalTorus a) (hpre : SubgroupFunctor.range a = (SubgroupFunctor.range t).comap (π ≫ d))
    (u : A.toGrp ≅ A.toGrp) (hu : u.hom ≫ a = a ≫ c.hom) : IsTorus (kernel (diffHom u)) := by
  let b := toAlgebraicClosure F
  let B := GroupScheme.baseChange b
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  let := ha.1.isRelativeTorus.isAffineHom
  obtain ⟨P,hP⟩ := ht.2
  obtain ⟨p,e,he⟩ := L.preservesSplitting
  have hb := P.preservesBorel
  have ht' := P.preservesTorus
  simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
    Category.comp_id] at hb ht'
  obtain ⟨v,hvT,hv⟩ := torus_alignment p.pinning e P.pair
    (by rw [he]; exact hb) (by rw [he]; exact ht')
  have hc' : IsSimplyConnectedDerivedCover (B.map d) (B.map π) :=
    hc.fieldBaseChange (AlgebraicClosure F)
  have hk : IsClosedSubgroup (kernelι (diffHom u)) := kernelι_isClosedImmersion _
  apply IsTorus.of_baseChange (K := AlgebraicClosure F)
  apply IsSplitTorus.isTorus
  refine split_fixed_of_preimage p.pinning e v hv hc' (B.mapIso c) ?_
    (B.map a) (ha.2.1.baseChange b) ?_ (B.mapIso u) ?_
    (B.map (kernelι (diffHom u))) (hk.baseChange b) ?_
  · rw [he]
    change B.map c.hom ≫ B.map π ≫ B.map d = (B.map π ≫ B.map d) ≫ B.map L.twist.hom
    simp only [← Functor.map_comp, hcl]
  · rw [hvT, ← hP, ← SubgroupFunctor.range_baseChange, hpre,
      SubgroupFunctor.comap_baseChange, SubgroupFunctor.range_baseChange, Functor.map_comp]
  · change B.map u.hom ≫ B.map a = B.map a ≫ B.map c.hom
    rw [← Functor.map_comp, hu, Functor.map_comp]
  · intro U x
    rw [← SubgroupFunctor.range_baseChange, SubgroupFunctor.mem_baseChange, mem_fixed,
      ← baseChangePointsEquiv_comp, MulEquiv.apply_eq_iff_eq]
    rfl

private theorem model
    {t : T.toGrp ⟶ L.group} (ht : L.Admissible t) :
    ∃ Y : EndoscopicTorus L, SubgroupFunctor.range Y.R.t = SubgroupFunctor.range t := by
  obtain ⟨e,he⟩ := twist_on_torus ht
  obtain ⟨D,C,d,π,hc⟩ := simplyConnectedDerivedCoverExistence F L.group
    L.quasiSplit.isConnectedReductive
  obtain ⟨c,hcl⟩ := lift_twist hc L.twist
  obtain ⟨A,a,ha,hpre⟩ := derivedCoverMaximalTorusComap F L.group D C d π hc T t ht.1
  obtain ⟨u,hu⟩ := restricts_to_preimage t a ha.2.1 (π ≫ d) hpre L.twist c e he hcl
  exact assemble ht e he hc c hcl ha hpre u hu (fixed_torus ht hc c hcl ha hpre u hu)

end EndoscopicTorus

/-- Every admissible torus admits an endoscopic torus model with the same image. -/
theorem endoscopicTorusModel : EndoscopicTorusModelStatement.{u} :=
  fun _ _ _ ht => EndoscopicTorus.model ht

end Langlands.Stabilization.TwistedElliptic
