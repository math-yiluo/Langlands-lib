import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementReductionProof
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Reductive.CommutingMultiplication
import Langlands.GroupScheme.Torus.Products
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectOfSection

/-! # Projections of a common central torus quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

namespace CommonEnlargement

variable {F : Type u} [Field F]
  {I G H B D : GroupScheme (Spec (CommRingCat.of F))}

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G}
  {R : TorusResolution i} {hG : IsConnectedReductive G} {θ : G ≅ G}

/-- The construction underlying `AdelicPair.nonempty_of_generation`, with the
    central torus quotient fixed in advance. -/
def pair (X : CentralTorusQuotient hG θ) (R : TorusResolution i)
    (hover : twistedCenter θ = center G ⊓ SubgroupFunctor.range i)
    (hgen : ∀ (K : GroupScheme (Spec (CommRingCat.of F))) (c : K ⟶ G),
      IsClosedSubgroup c →
      SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range c →
      twistedCenter θ ≤ SubgroupFunctor.range c →
      SubgroupFunctor.range i ≤ SubgroupFunctor.range c) : AdelicPair R := by
  have hi := R.closed
  have hI := R.coverI.isConnectedReductive
  have hZL : twistedCenter θ ≤ SubgroupFunctor.range i :=
    fun U _ hx => (hover.le U hx).2
  let h₀ := exists_maximalTorus_identityComponent_le R
  have h₁ := Classical.choose_spec h₀
  let s₁ := Classical.choose h₁
  have h₂ := Classical.choose_spec h₁
  let f₀ := Classical.choose h₂
  have hs₁ : IsMaximalTorus s₁ := (Classical.choose_spec h₂).1
  have hf₀ : f₀ ≫ R.t = s₁ ≫ identityComponentι I ≫ i := (Classical.choose_spec h₂).2
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono (identityComponentι I).hom.hom :=
    (IdentityComponent.isClosedSubgroup_identityComponentι I).mono_overHom
  have : Mono (identityComponentι I ≫ i).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  have hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range i := by
    rw [X.rangeι]
    exact hZL
  have ha : SubgroupFunctor.range (identityComponentι I ≫ i) ≤ SubgroupFunctor.range i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι I).hom.hom, by
      rw [Category.assoc]
      rfl⟩
  have gen : SubgroupFunctor.range i ≤
      (SubgroupFunctor.range (X.subImageι (identityComponentι I ≫ i) hI)).comap X.j := by
    have hc := SubgroupPreimage.isClosedSubgroup X.j
      (X.subImageι (identityComponentι I ≫ i) hI)
      (X.subImageι_closed (identityComponentι I ≫ i) hI)
    rw [← SubgroupPreimage.range_inclusion]
    refine hgen _ _ hc ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      exact X.range_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    · rw [SubgroupPreimage.range_inclusion]
      exact X.twistedCenter_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
  have hwker : SubgroupFunctor.range (kernelι R.v) = (SubgroupFunctor.range i).comap R.t :=
    R.quotient.2.2.2.trans (CentralTorusQuotient.comap_toralCentralizer_eq i _ R.t R.centralizes)
  have hk := X.kernel_torusImageπ_comp R.t R.maxT.1 i R.v hwker hz
  have : Surjective R.v.hom.hom.left := R.quotient.2.1
  have hfl := X.torusV_flat_lfp R.t R.maxT.1 R.v hk R.torusV
  exact {
    H := X.H
    reductive := X.reductive
    Z := X.Z
    torus := X.torus
    j := X.j
    z := X.z
    closedJ := X.closedJ
    closedZ := X.closedZ
    central := X.central
    overlap := X.overlap.trans hover
    flat := inferInstance
    surjective := inferInstance
    presentation := inferInstance
    A := X.subImage (identityComponentι I ≫ i) hI
    connected := X.subImage_reductive (identityComponentι I ≫ i) hI
    a := X.subImageι (identityComponentι I ≫ i) hI
    closedA := X.subImageι_closed (identityComponentι I ≫ i) hI
    contains := X.range_z_le _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI)
    restrict := X.comap_j_eq _ _ _ (X.subImageπ_ι (identityComponentι I ≫ i) hI) i ha hz gen
    T := X.torusImage R.t R.maxT.1
    t := X.torusImageι R.t R.maxT.1
    maxT := X.torusImage_isMaximalTorus R.t R.maxT.1 R.maxT
    incl := X.torusIncl R.t R.maxT.1
    incl_spec := X.torusIncl_spec R.t R.maxT.1
    restrictT := X.torusImage_comap_j R.t R.maxT.1 R.maxT
    S := X.sImage R.t R.maxT.1 hs₁.1 f₀
    s := X.sImageι R.t R.maxT.1 hs₁.1 f₀
    torusS := X.sImage_isTorus R.t R.maxT.1 hs₁.1 f₀
    closedS := X.sImageι_closed R.t R.maxT.1 hs₁.1 f₀
    intersection := X.range_sImageι R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁
    v := X.torusV R.t R.maxT.1 R.v hk
    quotient := ⟨hfl.1, X.torusV_surjective R.t R.maxT.1 R.v hk, hfl.2,
      X.range_kernel_torusV R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁ i R.v hk hwker ha hz gen⟩
    v_spec := X.torusIncl_torusV R.t R.maxT.1 R.v hk }

/-- A projection on the original group and the auxiliary tori, before restriction
    to the connected subgroups. -/
structure Projection (H Z : GroupScheme (Spec (CommRingCat.of F)))
    (j : G ⟶ H) (z : Z ⟶ H) (P : AdelicPair R) where
  π : H ⟶ P.H
  original : j ≫ π = P.j
  f : Z ⟶ P.Z.toGrp
  torusMap : z ≫ π = f ≫ P.z
  s : P.Z.toGrp ⟶ Z
  sec : s ≫ f = 𝟙 _
  K : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus K.toGrp
  c : K.toGrp ⟶ Z
  closed : IsClosedSubgroup c
  ker : ∀ (U : Over (Spec (CommRingCat.of F))) (t : U ⟶ Z.X),
    t ≫ f.hom.hom = 1 ↔ ∃ y : U ⟶ K.X, y ≫ c.hom.hom = t

/-- The overlap gives a closed embedding with the sign appropriate to quotienting
    by the graph of a homomorphism. -/
private theorem negative (P : AdelicPair R) (zl : D ⟶ G) (hcl : IsClosedSubgroup zl)
    (h : SubgroupFunctor.range zl = (SubgroupFunctor.range P.z).comap P.j) :
    ∃ e : D ⟶ P.Z.toGrp, IsClosedSubgroup e ∧
      e.hom.hom ≫ P.z.hom.hom = (zl.hom.hom ≫ P.j.hom.hom)⁻¹ := by
  have hle : SubgroupFunctor.range (zl ≫ P.j) ≤ SubgroupFunctor.range P.z := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ zl.hom.hom ∈ ((SubgroupFunctor.range P.z).comap P.j).carrier U := by
      rw [← h]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hy
  have hz : (SubgroupFunctor.range P.z).IsRepresentedBy P.z := ⟨P.closedZ.mono_overHom, rfl⟩
  let d := hz.factorHom (zl ≫ P.j) hle
  have hd : d ≫ P.z = zl ≫ P.j := hz.factorHom_comp _ _
  have hc : IsClosedSubgroup d := IsClosedSubgroup.of_comp P.closedZ (by
    rw [hd]
    exact hcl.comp P.closedJ)
  let : IsMonHom d.hom.hom⁻¹ := Semidirect.isMonHom_of_mul_comp _ (by
    intro U x y
    rw [GrpObj.comp_inv, GrpObj.comp_inv, GrpObj.comp_inv, MonObj.mul_comp,
      mul_inv_rev, mul_comm])
  refine ⟨Grp.homMk d.hom.hom⁻¹, ?_, ?_⟩
  · have : IsIso ((𝟙 D.X)⁻¹ : D.X ⟶ D.X) :=
      ⟨⟨(𝟙 D.X)⁻¹, by rw [GrpObj.comp_inv, Category.comp_id, inv_inv],
        by rw [GrpObj.comp_inv, Category.comp_id, inv_inv]⟩⟩
    have : IsIso ((𝟙 D.X)⁻¹ : D.X ⟶ D.X).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (𝟙 D.X)⁻¹))
    have : IsClosedImmersion d.hom.hom.left := hc
    change IsClosedImmersion (d.hom.hom⁻¹).left
    rw [show d.hom.hom⁻¹ = (𝟙 D.X)⁻¹ ≫ d.hom.hom by
      rw [GrpObj.inv_comp, Category.id_comp], Over.comp_left]
    infer_instance
  · change d.hom.hom⁻¹ ≫ P.z.hom.hom = _
    rw [GrpObj.inv_comp, ← Grp.comp_hom_hom, hd, Grp.comp_hom_hom]

/-- Descend multiplication after projecting the auxiliary torus. -/
private theorem descend (X : CentralTorusQuotient hG θ) (P : AdelicPair R)
    (f : X.Z.toGrp ⟶ P.Z.toGrp)
    (he : X.e.hom.hom ≫ f.hom.hom ≫ P.z.hom.hom = (X.zl.hom.hom ≫ P.j.hom.hom)⁻¹) :
    ∃ π : X.H ⟶ P.H, X.j ≫ π = P.j ∧ X.z ≫ π = f ≫ P.z := by
  have hc : ∀ (U : Over (Spec (CommRingCat.of F))) (g : U ⟶ G.X) (t : U ⟶ X.Z.X),
      Commute (g ≫ P.j.hom.hom) (t ≫ (f ≫ P.z).hom.hom) := by
    intro U g t
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact (commute_of_mem_center (P.central U
      (SubgroupFunctor.mem_range.mpr ⟨t ≫ f.hom.hom, rfl⟩)) _).symm
  let r := prodHom P.j (f ≫ P.z) hc
  have h1 : (lift X.zl X.e).hom.hom ≫ r.hom.hom = 1 := by
    dsimp only [r]
    rw [comp_prodHom,
      productPointsEquiv_fst, productPointsEquiv_snd, lift_hom_fst, lift_hom_snd,
      Grp.comp_hom_hom, he, mul_inv_cancel]
  have hk : kernelι X.q ≫ r = 0 := by
    apply Grp.hom_ext
    change (kernelι X.q).hom.hom ≫ r.hom.hom = 1
    obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff _).mp (ZExtensionPushout.kernelι_comp_eq_one X.q)
    rw [← hκ, Category.assoc, h1, MonObj.comp_one]
  let π := FpqcHomDescent.hom X.q r hk
  have hπ : X.q ≫ π = r := FpqcHomDescent.fac X.q r hk
  refine ⟨π, ?_, ?_⟩
  · rw [CentralTorusQuotient.j, Category.assoc, hπ]
    exact prodInl_prodHom _ _ _
  · rw [CentralTorusQuotient.z, Category.assoc, hπ]
    exact prodInr_prodHom _ _ _

private theorem ker_fst (A B : GroupScheme (Spec (CommRingCat.of F)))
    (U : Over (Spec (CommRingCat.of F))) (t : U ⟶ (A ⊗ B).X) :
    t ≫ (fst A B).hom.hom = 1 ↔ ∃ y : U ⟶ B.X, y ≫ (prodInr A B).hom.hom = t := by
  rw [fst_hom_hom]
  constructor
  · intro ht
    refine ⟨t ≫ snd A.X B.X, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, ZExtensionPushout.prodInr_hom_fst, MonObj.comp_one, ht]
    · rw [Category.assoc, ZExtensionPushout.prodInr_hom_snd, Category.comp_id]
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, ZExtensionPushout.prodInr_hom_fst, MonObj.comp_one]

private theorem ker_snd (A B : GroupScheme (Spec (CommRingCat.of F)))
    (U : Over (Spec (CommRingCat.of F))) (t : U ⟶ (A ⊗ B).X) :
    t ≫ (snd A B).hom.hom = 1 ↔ ∃ y : U ⟶ A.X, y ≫ (prodInl A B).hom.hom = t := by
  rw [snd_hom_hom]
  constructor
  · intro ht
    refine ⟨t ≫ fst A.X B.X, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, ZExtensionPushout.prodInl_hom_fst, Category.comp_id]
    · rw [Category.assoc, ZExtensionPushout.prodInl_hom_snd, MonObj.comp_one, ht]
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, ZExtensionPushout.prodInl_hom_snd, MonObj.comp_one]

/-- Two enlargements with the same twisted centre as overlap have a common quotient
    built using the product of their auxiliary tori. The subgroups being enlarged
    need not agree. -/
theorem exists_projections {I' : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I'.X.hom] [IsAffineHom I'.X.hom] {i' : I' ⟶ G} {R' : TorusResolution i'}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (P : AdelicPair R) (P' : AdelicPair R')
    (ho : (SubgroupFunctor.range P.z).comap P.j = twistedCenter θ)
    (ho' : (SubgroupFunctor.range P'.z).comap P'.j = twistedCenter θ) :
    ∃ X : CentralTorusQuotient hG θ, Nonempty (Projection X.H X.Z.toGrp X.j X.z P) ∧
      Nonempty (Projection X.H X.Z.toGrp X.j X.z P') := by
  obtain ⟨ZL, zl, _, _, hzl, hrange, _, _⟩ := exists_twistedCenter_torus hG θ
  obtain ⟨b, hb, eb⟩ := negative P zl hzl (hrange.trans ho.symm)
  obtain ⟨b', _, eb'⟩ := negative P' zl hzl (hrange.trans ho'.symm)
  have ht := P.torus.tensor P'.torus
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := P.Z.toGrp ⊗ P'.Z.toGrp, comm := ht.isCommMonObj }
  let e : ZL ⟶ Z.toGrp := lift b b'
  have he : IsClosedSubgroup e := isClosedSubgroup_lift b b' hb
  have hZr : IsConnectedReductive Z.toGrp := ht.isConnectedReductive_of_fieldSplitting
  have : Smooth Z.toGrp.X.hom := hZr.smooth
  have : IsAffineHom Z.toGrp.X.hom := hZr.isAffineHom
  have hP : IsConnectedReductive (G ⊗ Z.toGrp) :=
    (directProductReductive F G Z.toGrp).2.1 hG hZr
  have : Smooth (G ⊗ Z.toGrp).X.hom := hP.smooth
  have : IsAffineHom (G ⊗ Z.toGrp).X.hom := hP.isAffineHom
  have hcent : IsCentral (lift zl e) := isCentral_lift zl e
    ((isCentral_iff_range_le_center zl).mpr (by rw [hrange]; exact fun _ _ hx => hx.1))
  obtain ⟨H, q, hHs, hHa, hq⟩ := normalSubgroupQuotient F (G ⊗ Z.toGrp) ZL (lift zl e)
    (isClosedSubgroup_lift zl e hzl) hcent.range_isNormal
  let X : CentralTorusQuotient hG θ := ⟨ZL, zl, hzl, hrange, Z, ht, e, he, H, q, hHs, hHa, hq⟩
  let f := fst P.Z.toGrp P'.Z.toGrp
  let g := snd P.Z.toGrp P'.Z.toGrp
  let u := prodInl P.Z.toGrp P'.Z.toGrp
  let v := prodInr P.Z.toGrp P'.Z.toGrp
  have hu : u ≫ f = 𝟙 _ := by
    apply Grp.hom_ext
    exact ZExtensionPushout.prodInl_hom_fst _ _
  have hv : v ≫ g = 𝟙 _ := by
    apply Grp.hom_ext
    exact ZExtensionPushout.prodInr_hom_snd _ _
  have : IsSeparated (P.Z.toGrp ⊗ P'.Z.toGrp).X.hom := fieldSeparated F _
  refine ⟨X, ?_, ?_⟩
  · obtain ⟨π, hj, hz⟩ := descend X P f (by
      change (lift b b').hom.hom ≫ fst P.Z.X P'.Z.X ≫ P.z.hom.hom = _
      rw [← Category.assoc, lift_hom_fst]
      exact eb)
    exact ⟨⟨π, hj, f, hz, u, hu, P'.Z, P'.torus, v,
      IsClosedSubgroup.of_comp_eq_id v g hv, ker_fst _ _⟩⟩
  · obtain ⟨π, hj, hz⟩ := descend X P' g (by
      change (lift b b').hom.hom ≫ snd P.Z.X P'.Z.X ≫ P'.z.hom.hom = _
      rw [← Category.assoc, lift_hom_snd]
      exact eb')
    exact ⟨⟨π, hj, g, hz, v, hv, P.Z, P.torus, u,
      IsClosedSubgroup.of_comp_eq_id u f hu, ker_snd _ _⟩⟩

end CommonEnlargement

end Langlands.Stabilization.TwistedElliptic
