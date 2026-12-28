import Langlands.Stabilization.TwistedElliptic.ResolutionVolume
import Langlands.Stabilization.TwistedElliptic.CentralEnlargement
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof

/-! # Changing the tori while preserving the enlarged groups and volume -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {M N : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

private theorem model_le (M N : StableModel L q) :
    SubgroupFunctor.range M.i ≤ SubgroupFunctor.range N.i := by
  have : Mono N.i.hom.hom := N.closed.mono_overHom
  obtain ⟨hs, hf, hc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) N.i
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, M.geometric, N.geometric]

variable (P : Enlargement M R)

private theorem commute_j_z (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ L.group.X)
    (y : U ⟶ P.Z.X) : Commute (x ≫ P.j.hom.hom) (y ≫ P.z.hom.hom) :=
  (((isCentral_iff_range_le_center P.z).mpr P.central).commute_values P.j U y x).symm

private def product : L.group ⊗ P.Z.toGrp ⟶ P.H := prodHom P.j P.z (commute_j_z P)

private theorem product_apply {U : Over (Spec (CommRingCat.of F))}
    (x : U ⟶ (L.group ⊗ P.Z.toGrp).X) :
    x ≫ (product P).hom.hom = ((x ≫ fst L.group.X P.Z.X) ≫ P.j.hom.hom) *
      ((x ≫ snd L.group.X P.Z.X) ≫ P.z.hom.hom) := by
  rw [product, comp_prodHom, productPointsEquiv_fst, productPointsEquiv_snd]

private theorem product_fppf :
    Flat (product P).hom.hom.left ∧ Surjective (product P).hom.hom.left ∧
      LocallyOfFinitePresentation (product P).hom.hom.left := by
  have h : (product P).hom.hom =
      (β_ L.group.X P.Z.X).hom ≫ subgroupMultiplication P.z P.j := by
    have he := product_apply P (𝟙 _)
    simp only [Category.id_comp] at he
    rw [he, subgroupMultiplication, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      braiding_hom_fst, braiding_hom_snd]
    exact (commute_j_z P _ _ _).eq
  have := P.flat
  have := P.surjective
  have := P.presentation
  rw [h, Over.comp_left]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem common_embedding {C : GroupScheme (Spec (CommRingCat.of F))}
    (c : C ⟶ L.group) (hc : IsClosedSubgroup c)
    (hr : SubgroupFunctor.range c = twistedCenter L.twist) :
    ∃ e : C ⟶ P.Z.toGrp, IsClosedSubgroup e ∧
      ∀ {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ C.X),
        (x ≫ e.hom.hom) ≫ P.z.hom.hom = ((x ≫ c.hom.hom) ≫ P.j.hom.hom)⁻¹ := by
  have : Mono (c ≫ P.j).hom.hom := (hc.comp P.closedJ).mono_overHom
  have : Mono P.z.hom.hom := P.closedZ.mono_overHom
  have le : SubgroupFunctor.range (c ≫ P.j) ≤ SubgroupFunctor.range P.z := by
    intro U y hy
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    rw [Grp.comp_hom_hom, ← Category.assoc, ← SubgroupFunctor.mem_comap, P.overlap, ← hr]
    exact SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := SubgroupFunctor.exists_factor_of_range_le le
  have hca : IsClosedSubgroup a := IsClosedSubgroup.of_comp P.closedZ (ha.symm ▸ hc.comp P.closedJ)
  let e : C ⟶ P.Z.toGrp := Grp.homMk (a.hom.hom ≫ ι[P.Z.X])
  refine ⟨e, ?_, ?_⟩
  · have : IsIso ι[P.Z.X].left := (Over.forget _).map_isIso ι[P.Z.X]
    have : IsClosedImmersion a.hom.hom.left := hca
    change IsClosedImmersion (a.hom.hom.left ≫ ι[P.Z.X].left)
    infer_instance
  · intro U x
    change (x ≫ a.hom.hom ≫ ι[P.Z.X]) ≫ P.z.hom.hom = _
    rw [← Category.assoc x, show (x ≫ a.hom.hom) ≫ ι[P.Z.X] = (x ≫ a.hom.hom)⁻¹ from rfl,
      GrpObj.inv_comp, Category.assoc, ← Grp.comp_hom_hom, ha, Grp.comp_hom_hom, Category.assoc]

private theorem product_kernel {C : GroupScheme (Spec (CommRingCat.of F))}
    (c : C ⟶ L.group) (hr : SubgroupFunctor.range c = twistedCenter L.twist)
    (e : C ⟶ P.Z.toGrp) (he : ∀ {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ C.X),
      (x ≫ e.hom.hom) ≫ P.z.hom.hom = ((x ≫ c.hom.hom) ≫ P.j.hom.hom)⁻¹) :
    SubgroupFunctor.range (kernelι (product P)) = SubgroupFunctor.range (lift c e) := by
  have : Mono P.z.hom.hom := P.closedZ.mono_overHom
  apply le_antisymm
  · intro U w hw
    rw [mem_range_kernelι_iff, product_apply] at hw
    have hx : w ≫ fst L.group.X P.Z.X ∈ (SubgroupFunctor.range c).carrier U := by
      rw [hr, ← P.overlap, SubgroupFunctor.mem_comap, eq_inv_of_mul_eq_one_left hw]
      exact ((SubgroupFunctor.range P.z).carrier U).inv_mem
        (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
    obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨x, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_hom_fst, hx]
    · rw [Category.assoc, lift_hom_snd]
      apply (cancel_mono P.z.hom.hom).mp
      rw [he, hx, eq_inv_of_mul_eq_one_right hw]
  · intro U w hw
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hw
    rw [mem_range_kernelι_iff, product_apply, Category.assoc x _ (fst _ _), lift_hom_fst,
      Category.assoc x _ (snd _ _), lift_hom_snd, he, mul_inv_cancel]

private structure ReplacementTori (S : TorusResolution N.i)
    {H I : GroupScheme (Spec (CommRingCat.of F))} (j : L.group ⟶ H) (i : I ⟶ H) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ H
  maxT : IsMaximalTorus t
  incl : S.T.toGrp ⟶ T.toGrp
  incl_spec : incl ≫ t = S.t ≫ j
  restrictT : (SubgroupFunctor.range t).comap j = SubgroupFunctor.range S.t
  A : CommGroupScheme (Spec (CommRingCat.of F))
  s : A.toGrp ⟶ T.toGrp
  torusS : IsTorus A.toGrp
  closedS : IsClosedSubgroup s
  intersection : SubgroupFunctor.range s = (SubgroupFunctor.range i).comap t
  v : T.toGrp ⟶ S.V.toGrp
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) v
  v_spec : incl ≫ v = S.v

variable {hG : IsConnectedReductive L.group} (X : CentralTorusQuotient hG L.twist)

private theorem comap_product {I : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ X.H)
    (hz : SubgroupFunctor.range X.z ≤ SubgroupFunctor.range i)
    (hr : (SubgroupFunctor.range i).comap X.j = SubgroupFunctor.range N.i) :
    (SubgroupFunctor.range i).comap X.q =
      (SubgroupFunctor.range N.i).comap (fst L.group X.Z.toGrp) := by
  rw [← hr]
  have h (U : Over (Spec (CommRingCat.of F))) (w : U ⟶ (L.group ⊗ X.Z.toGrp).X) :
      w ∈ ((SubgroupFunctor.range i).comap X.q).carrier U ↔
        w ∈ (((SubgroupFunctor.range i).comap X.j).comap (fst L.group X.Z.toGrp)).carrier U := by
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, fst_hom_hom]
    have hz' := hz U (SubgroupFunctor.mem_range.mpr ⟨w ≫ snd L.group.X X.Z.X, rfl⟩)
    have hw := X.lift_comp_q_eq (w ≫ fst L.group.X X.Z.X) (w ≫ snd L.group.X X.Z.X)
    have hl : lift (w ≫ fst L.group.X X.Z.X) (w ≫ snd L.group.X X.Z.X) = w := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
      · rw [CartesianMonoidalCategory.lift_snd]
    rw [hl] at hw
    rw [hw]
    constructor
    · intro hw'
      simpa only [mul_inv_cancel_right] using
        ((SubgroupFunctor.range i).carrier U).mul_mem hw'
          (((SubgroupFunctor.range i).carrier U).inv_mem hz')
    · exact fun hx => ((SubgroupFunctor.range i).carrier U).mul_mem hx hz'
  exact le_antisymm (fun U _ => (h U _).mp) (fun U _ => (h U _).mpr)

set_option maxHeartbeats 1600000 in
private theorem tori_of_quotient (N : StableModel L q) (S : TorusResolution N.i)
    {I : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ X.H) (hi : IsClosedSubgroup i)
    (hz : SubgroupFunctor.range X.z ≤ SubgroupFunctor.range i)
    (hr : (SubgroupFunctor.range i).comap X.j = SubgroupFunctor.range N.i) :
    Nonempty (ReplacementTori S X.j i) := by
  have hI := S.coverI.isConnectedReductive
  obtain ⟨B, b, f, hb, hf⟩ := exists_maximalTorus_identityComponent_le S
  have : Mono N.i.hom.hom := N.closed.mono_overHom
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono (identityComponentι N.I).hom.hom :=
    (IdentityComponent.isClosedSubgroup_identityComponentι N.I).mono_overHom
  let a := identityComponentι N.I ≫ N.i
  have : Mono a.hom.hom := by
    rw [show a = identityComponentι N.I ≫ N.i from rfl, Grp.comp_hom_hom]
    infer_instance
  have ha : SubgroupFunctor.range a ≤ SubgroupFunctor.range N.i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι N.I).hom.hom, by
      rw [Category.assoc]
      rfl⟩
  have hc : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range N.i := by
    rw [X.rangeι]
    exact N.twistedCenter_le
  have gen : SubgroupFunctor.range N.i ≤
      (SubgroupFunctor.range (X.subImageι a hI)).comap X.j := by
    have hclosed := SubgroupPreimage.isClosedSubgroup X.j (X.subImageι a hI)
      (X.subImageι_closed a hI)
    rw [← SubgroupPreimage.range_inclusion]
    refine N.range_le_of_isClosedSubgroup _ _ hclosed ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      exact X.range_le_comap_j _ _ _ (X.subImageπ_ι a hI)
    · rw [SubgroupPreimage.range_inclusion]
      exact X.twistedCenter_le_comap_j _ _ _ (X.subImageπ_ι a hI)
  have heq : SubgroupFunctor.range (X.subImageι a hI) = SubgroupFunctor.range i := by
    have : Mono (X.subImageι a hI).hom.hom := (X.subImageι_closed a hI).mono_overHom
    apply SubgroupFunctor.range_eq_of_comap_eq_of_fppf X.q
    rw [X.comap_q_eq _ _ _ (X.subImageπ_ι a hI) N.i ha hc gen]
    exact (comap_product X i hz hr).symm
  have hw : SubgroupFunctor.range (kernelι S.v) = (SubgroupFunctor.range N.i).comap S.t :=
    S.quotient.2.2.2.trans (CentralTorusQuotient.comap_toralCentralizer_eq N.i _ S.t S.centralizes)
  have hk := X.kernel_torusImageπ_comp S.t S.maxT.1 N.i S.v hw hc
  have : Surjective S.v.hom.hom.left := S.quotient.2.1
  have hfl := X.torusV_flat_lfp S.t S.maxT.1 S.v hk S.torusV
  exact ⟨{
    T := X.torusImage S.t S.maxT.1
    t := X.torusImageι S.t S.maxT.1
    maxT := X.torusImage_isMaximalTorus S.t S.maxT.1 S.maxT
    incl := X.torusIncl S.t S.maxT.1
    incl_spec := X.torusIncl_spec S.t S.maxT.1
    restrictT := X.torusImage_comap_j S.t S.maxT.1 S.maxT
    A := X.sImage S.t S.maxT.1 hb.1 f
    s := X.sImageι S.t S.maxT.1 hb.1 f
    torusS := X.sImage_isTorus S.t S.maxT.1 hb.1 f
    closedS := X.sImageι_closed S.t S.maxT.1 hb.1 f
    intersection := by rw [← heq]; exact X.range_sImageι S.t S.maxT.1 hb.1 f a hI b hf hb
    v := X.torusV S.t S.maxT.1 S.v hk
    quotient := ⟨hfl.1, X.torusV_surjective S.t S.maxT.1 S.v hk, hfl.2,
      X.range_kernel_torusV S.t S.maxT.1 hb.1 f a hI b hf hb N.i S.v hk hw ha hc gen⟩
    v_spec := X.torusIncl_torusV S.t S.maxT.1 S.v hk }⟩

private theorem restrict_model (N : StableModel L q) :
    (SubgroupFunctor.range P.i).comap P.j = SubgroupFunctor.range N.i :=
  P.restrict.trans (le_antisymm (model_le M N) (model_le N M))

private theorem replace_tori (N : StableModel L q) (S : TorusResolution N.i) :
    Nonempty (ReplacementTori S P.j P.i) := by
  have hL := L.quasiSplit.isConnectedReductive
  obtain ⟨C, c, _, _, hc, hr, _, _⟩ := exists_twistedCenter_torus hL L.twist
  obtain ⟨e, hclosed, he⟩ := common_embedding P c hc hr
  obtain ⟨hflat, hsurj, hfp⟩ := product_fppf P
  let Y : CentralTorusQuotient hL L.twist := {
    ZL := C
    zl := c
    closedι := hc
    rangeι := hr
    Z := P.Z
    torus := P.torus
    e := e
    closedE := hclosed
    H := P.H
    q := product P
    smoothH := P.reductive.smooth
    affineH := P.reductive.isAffineHom
    quotient := ⟨hflat, hsurj, hfp, product_kernel P c hr e he⟩ }
  have hj : Y.j = P.j := prodInl_prodHom P.j P.z (commute_j_z P)
  have hz : Y.z = P.z := prodInr_prodHom P.j P.z (commute_j_z P)
  rw [← hj]
  apply tori_of_quotient Y N S P.i P.closedI
  · rw [hz]
    exact P.contains
  · rw [hj]
    exact restrict_model P N

private def replace (N : StableModel L q) (S : TorusResolution N.i)
    (A : ReplacementTori S P.j P.i) : Enlargement N S where
  H := P.H
  reductive := P.reductive
  Z := P.Z
  torus := P.torus
  j := P.j
  z := P.z
  closedJ := P.closedJ
  closedZ := P.closedZ
  central := P.central
  overlap := P.overlap
  flat := P.flat
  surjective := P.surjective
  presentation := P.presentation
  twist := P.twist
  onGroup := P.onGroup
  onCenter := P.onCenter
  I := P.I
  connected := P.connected
  i := P.i
  closedI := P.closedI
  contains := P.contains
  restrict := restrict_model P N
  T := A.T
  t := A.t
  maxT := A.maxT
  incl := A.incl
  incl_spec := A.incl_spec
  restrictT := A.restrictT
  S := A.A
  s := A.s
  torusS := A.torusS
  closedS := A.closedS
  intersection := A.intersection
  v := A.v
  quotient := A.quotient
  v_spec := A.v_spec

end Enlargement

set_option maxHeartbeats 1800000 in
/-- Changing the resolution at a fixed point preserves existence of an
enlargement with normalized volume. -/
theorem resolutionVolume : ResolutionVolumeStatement.{u} := by
  intro F _ _ L G θ D q M R P dx hx N S
  obtain ⟨A⟩ := Enlargement.replace_tori P N S
  let Q := Enlargement.replace P N S A
  let dy : Q.Volume D := ⟨dx.topology, dx.measure⟩
  obtain ⟨Y, hY⟩ := hx
  let Z : Q.Inner D := ⟨Y.B, Y.reductive, Y.e, Y.descent⟩
  exact ⟨Q, dy, Z, hY⟩

end Langlands.Stabilization.TwistedElliptic
