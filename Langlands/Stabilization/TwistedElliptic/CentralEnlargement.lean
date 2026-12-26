import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.Stabilization.TwistedElliptic.TorusResolutionReduction
import Langlands.GroupScheme.ZExtensionPushout
import Langlands.GroupScheme.Reductive.CentralResidueKernelMultiplicativeType
import Langlands.GroupScheme.Commutative.MultiplicativePartQuotient
import Langlands.GroupScheme.Torus.MultiplicativeTypeTorusEmbedding
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Reductive.RelativeCentralQuotientCenter
import Langlands.GroupScheme.SubgroupIntersection
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.Reductive.CenterExistenceProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.SubgroupFunctor.FppfComap

/-! # The central torus enlargement `(G × Z)/Z_L` of IV.2 -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

section CentralEnlargement

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The twisted centre of a connected reductive group has a closed representative which
embeds as a closed subgroup of a torus. -/
theorem exists_twistedCenter_torus (hG : IsConnectedReductive G) (θ : G ≅ G) :
    ∃ (ZL : GroupScheme (Spec (CommRingCat.of k))) (zl : ZL ⟶ G)
      (Z : CommGroupScheme (Spec (CommRingCat.of k))) (e : ZL ⟶ Z.toGrp),
      IsClosedSubgroup zl ∧ SubgroupFunctor.range zl = twistedCenter θ ∧
        IsTorus Z.toGrp ∧ IsClosedSubgroup e := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsSeparated G.X.hom := fieldSeparated k G
  obtain ⟨Zc, zc, hz⟩ := schemeTheoreticCenterExistence k G hG
  obtain ⟨C, c, hc, hcclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable θ.hom
  let zl := subgroupIntersectionHom zc c
  have hι : IsClosedSubgroup zl := isClosedSubgroup_subgroupIntersectionHom hz.1 hcclosed
  have hrange : SubgroupFunctor.range zl = twistedCenter θ := by
    rw [range_subgroupIntersectionHom, hz.2, hc.2]
    rfl
  have hcent : IsCentral zl :=
    (isCentral_iff_range_le_center zl).mpr (by
      rw [hrange]
      exact fun _ _ hx => hx.1)
  have hmult := CentralResidueKernelMultiplicativeType.isMultiplicativeType_of_central_closedSubgroup
    hG zl hι hcent
  obtain ⟨T, e, hT, he⟩ :=
    multiplicativeTypeTorusEmbedding _ _ (MultiplicativePart.isRelativeMultiplicativeType hmult)
  have hT' : IsTorus T := hT.isTorus
  exact ⟨_, zl, { toGrp := T, comm := hT'.isCommMonObj }, e, hι, hrange, hT', he⟩

/-- The quotient `(G × Z)/Z_L` of IV.2, for a closed embedding `e` of the twisted centre
`Z_L` into a torus `Z`; `Z_L` sits in `G × Z` through `x ↦ (x, e x)`. -/
structure CentralTorusQuotient (hG : IsConnectedReductive G) (θ : G ≅ G) where
  ZL : GroupScheme (Spec (CommRingCat.of k))
  zl : ZL ⟶ G
  closedι : IsClosedSubgroup zl
  rangeι : SubgroupFunctor.range zl = twistedCenter θ
  Z : CommGroupScheme (Spec (CommRingCat.of k))
  torus : IsTorus Z.toGrp
  e : ZL ⟶ Z.toGrp
  closedE : IsClosedSubgroup e
  H : GroupScheme (Spec (CommRingCat.of k))
  q : G ⊗ Z.toGrp ⟶ H
  smoothH : Smooth H.X.hom
  affineH : IsAffineHom H.X.hom
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (lift zl e)) q

section Product

variable {A B C : GroupScheme (Spec (CommRingCat.of k))}

@[reassoc]
theorem lift_hom_fst (f : A ⟶ B) (g : A ⟶ C) : (lift f g).hom.hom ≫ fst B.X C.X = f.hom.hom := by
  change lift f.hom.hom g.hom.hom ≫ fst B.X C.X = _
  rw [CartesianMonoidalCategory.lift_fst]

@[reassoc]
theorem lift_hom_snd (f : A ⟶ B) (g : A ⟶ C) : (lift f g).hom.hom ≫ snd B.X C.X = g.hom.hom := by
  change lift f.hom.hom g.hom.hom ≫ snd B.X C.X = _
  rw [CartesianMonoidalCategory.lift_snd]

theorem fst_hom_hom : (fst A B).hom.hom = fst A.X B.X := rfl

theorem snd_hom_hom : (snd A B).hom.hom = snd A.X B.X := rfl

/-- A point of a product is the product of its two coordinate inclusions. -/
theorem lift_eq_mul {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ A.X) (y : T ⟶ B.X) :
    (lift x y : T ⟶ (A ⊗ B).X) =
      (x ≫ (prodInl A B).hom.hom : T ⟶ (A ⊗ B).X) * (y ≫ (prodInr A B).hom.hom : T ⟶ (A ⊗ B).X) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.lift_fst, MonObj.mul_comp, Category.assoc, Category.assoc,
      ZExtensionPushout.prodInl_hom_fst, ZExtensionPushout.prodInr_hom_fst, Category.comp_id,
      MonObj.comp_one, mul_one]
  · rw [CartesianMonoidalCategory.lift_snd, MonObj.mul_comp, Category.assoc, Category.assoc,
      ZExtensionPushout.prodInl_hom_snd, ZExtensionPushout.prodInr_hom_snd, Category.comp_id,
      MonObj.comp_one, one_mul]

theorem isClosedSubgroup_lift (f : A ⟶ B) (g : A ⟶ C) (hf : IsClosedSubgroup f) :
    IsClosedSubgroup (lift f g) := by
  have : IsSeparated C.X.hom := fieldSeparated k C
  have : IsSeparated (fst B.X C.X).left := by
    change IsSeparated (pullback.fst B.X.hom C.X.hom)
    infer_instance
  have : IsClosedImmersion f.hom.hom.left := hf
  have he : (lift f g).hom.hom.left ≫ (fst B.X C.X).left = f.hom.hom.left := by
    rw [← Over.comp_left, lift_hom_fst]
  have : IsClosedImmersion ((lift f g).hom.hom.left ≫ (fst B.X C.X).left) := by
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp _ (fst B.X C.X).left

theorem isCentral_lift {Z : CommGroupScheme (Spec (CommRingCat.of k))} (f : A ⟶ B)
    (g : A ⟶ Z.toGrp) (hc : IsCentral f) : IsCentral (lift f g) := by
  intro T x T' a w
  show _ * _ = _ * _
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, lift_hom_fst]
    have h := hc T x T' a (w ≫ fst B.X Z.X)
    simpa only [Category.assoc] using h.eq
  · rw [MonObj.mul_comp, MonObj.mul_comp]
    exact mul_comm _ _

end Product

namespace CentralTorusQuotient

theorem nonempty (hG : IsConnectedReductive G) (θ : G ≅ G) :
    Nonempty (CentralTorusQuotient hG θ) := by
  obtain ⟨ZL, zl, Z, e, hzl, hrange, hZ, he⟩ := exists_twistedCenter_torus hG θ
  have hZr : IsConnectedReductive Z.toGrp := hZ.isConnectedReductive_of_fieldSplitting
  have : Smooth Z.toGrp.X.hom := hZr.smooth
  have : IsAffineHom Z.toGrp.X.hom := hZr.isAffineHom
  have hP : IsConnectedReductive (G ⊗ Z.toGrp) :=
    (directProductReductive k G Z.toGrp).2.1 hG hZr
  have : Smooth (G ⊗ Z.toGrp).X.hom := hP.smooth
  have : IsAffineHom (G ⊗ Z.toGrp).X.hom := hP.isAffineHom
  have hcent : IsCentral (lift zl e) := isCentral_lift zl e
    ((isCentral_iff_range_le_center zl).mpr (by rw [hrange]; exact fun _ _ hx => hx.1))
  obtain ⟨H, q, hHs, hHa, hq⟩ := normalSubgroupQuotient k (G ⊗ Z.toGrp) ZL (lift zl e)
    (isClosedSubgroup_lift zl e hzl) hcent.range_isNormal
  exact ⟨⟨ZL, zl, hzl, hrange, Z, hZ, e, he, H, q, hHs, hHa, hq⟩⟩

variable {hG : IsConnectedReductive G} {θ : G ≅ G} (X : CentralTorusQuotient hG θ)

attribute [instance] smoothH affineH

instance : Smooth X.Z.toGrp.X.hom := X.torus.isConnectedReductive_of_fieldSplitting.smooth

instance : IsAffineHom X.Z.toGrp.X.hom :=
  X.torus.isConnectedReductive_of_fieldSplitting.isAffineHom

instance : ConnectedSpace X.Z.toGrp.X.left :=
  X.torus.isConnectedReductive_of_fieldSplitting.connectedSpace

theorem product_reductive : IsConnectedReductive (G ⊗ X.Z.toGrp) :=
  (directProductReductive k G X.Z.toGrp).2.1 hG X.torus.isConnectedReductive_of_fieldSplitting

instance : Flat X.q.hom.hom.left := X.quotient.1

instance : Surjective X.q.hom.hom.left := X.quotient.2.1

instance : LocallyOfFinitePresentation X.q.hom.hom.left := X.quotient.2.2.1

instance : QuasiCompact X.q.hom.hom.left := by
  have : IsSeparated X.H.X.hom := fieldSeparated k X.H
  have : QuasiCompact (X.q.hom.hom.left ≫ X.H.X.hom) := by
    rw [Over.w X.q.hom.hom]
    have := X.product_reductive.isAffineHom
    infer_instance
  exact QuasiCompact.of_comp X.q.hom.hom.left X.H.X.hom

theorem comp_q_eq_one_iff {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ (G ⊗ X.Z.toGrp).X) :
    g ≫ X.q.hom.hom = 1 ↔ ∃ κ : T ⟶ X.ZL.X, κ ≫ (lift X.zl X.e).hom.hom = g := by
  rw [← mem_range_kernelι_iff X.q g, X.quotient.2.2.2]
  exact SubgroupFunctor.mem_range

theorem lift_comp_q {T : Over (Spec (CommRingCat.of k))} (κ : T ⟶ X.ZL.X) :
    κ ≫ (lift X.zl X.e).hom.hom ≫ X.q.hom.hom = 1 := by
  rw [← Category.assoc]
  exact (X.comp_q_eq_one_iff _).mpr ⟨κ, rfl⟩

/-- The embedding of `G` in the enlargement. -/
def j : G ⟶ X.H := prodInl G X.Z.toGrp ≫ X.q

/-- The embedding of the central torus in the enlargement. -/
def z : X.Z.toGrp ⟶ X.H := prodInr G X.Z.toGrp ≫ X.q

theorem lift_comp_q_eq {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ G.X) (y : T ⟶ X.Z.X) :
    lift x y ≫ X.q.hom.hom = (x ≫ X.j.hom.hom : T ⟶ X.H.X) * (y ≫ X.z.hom.hom : T ⟶ X.H.X) := by
  rw [lift_eq_mul, MonObj.mul_comp, Category.assoc, Category.assoc]
  rfl

instance mono_e : Mono X.e.hom.hom := X.closedE.mono_overHom

instance mono_zl : Mono X.zl.hom.hom := X.closedι.mono_overHom

instance mono_j : Mono X.j.hom.hom := by
  apply ZExtensionPushout.mono_of_comp_eq_one
  intro T x hx
  obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff (x ≫ (prodInl G X.Z.toGrp).hom.hom)).mp hx
  have h2 := congrArg (· ≫ snd G.X X.Z.X) hκ
  simp only [Category.assoc, lift_hom_snd, ZExtensionPushout.prodInl_hom_snd,
    MonObj.comp_one] at h2
  have hκ1 : κ = 1 := by
    rw [← cancel_mono X.e.hom.hom, h2, MonObj.one_comp]
  have h1 := congrArg (· ≫ fst G.X X.Z.X) hκ
  simp only [Category.assoc, lift_hom_fst, ZExtensionPushout.prodInl_hom_fst,
    Category.comp_id] at h1
  rw [← h1, hκ1, MonObj.one_comp]

instance mono_z : Mono X.z.hom.hom := by
  apply ZExtensionPushout.mono_of_comp_eq_one
  intro T x hx
  obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff (x ≫ (prodInr G X.Z.toGrp).hom.hom)).mp hx
  have h1 := congrArg (· ≫ fst G.X X.Z.X) hκ
  simp only [Category.assoc, lift_hom_fst, ZExtensionPushout.prodInr_hom_fst,
    MonObj.comp_one] at h1
  have hκ1 : κ = 1 := by
    rw [← cancel_mono X.zl.hom.hom, h1, MonObj.one_comp]
  have h2 := congrArg (· ≫ snd G.X X.Z.X) hκ
  simp only [Category.assoc, lift_hom_snd, ZExtensionPushout.prodInr_hom_snd,
    Category.comp_id] at h2
  rw [← h2, hκ1, MonObj.one_comp]

theorem closedJ : IsClosedSubgroup X.j := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have := X.smoothH
  have := X.affineH
  exact HomImage.isClosedSubgroup_of_mono X.j

theorem closedZ : IsClosedSubgroup X.z := by
  have := IsTorus.smooth X.torus
  have := IsTorus.connectedSpace X.torus
  have := (IsTorus.isConnectedReductive_of_fieldSplitting X.torus).isAffineHom
  have := X.smoothH
  have := X.affineH
  exact HomImage.isClosedSubgroup_of_mono X.z

theorem central : SubgroupFunctor.range X.z ≤ center X.H := by
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have h1 : (y ≫ (prodInr G X.Z.toGrp).hom.hom : U ⟶ (G ⊗ X.Z.toGrp).X) ∈
      (center (G ⊗ X.Z.toGrp)).carrier U :=
    ZExtensionPushout.isCentral_prodInr G X.Z U y
  have h2 : ((y ≫ (prodInr G X.Z.toGrp).hom.hom) ≫ X.q.hom.hom : U ⟶ X.H.X) ∈
      (center X.H).carrier U := center_le_comap_of_flat_surjective_hom X.q U h1
  rw [Category.assoc] at h2
  exact h2

theorem overlap : (SubgroupFunctor.range X.z).comap X.j = twistedCenter θ := by
  rw [← X.rangeι]
  ext U g
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    have h : lift g w⁻¹ ≫ X.q.hom.hom = 1 := by
      rw [X.lift_comp_q_eq, GrpObj.inv_comp, hw, mul_inv_cancel]
    obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff _).mp h
    refine ⟨κ, ?_⟩
    have h1 := congrArg (· ≫ fst G.X X.Z.X) hκ
    simpa only [Category.assoc, lift_hom_fst, CartesianMonoidalCategory.lift_fst] using h1
  · rintro ⟨κ, rfl⟩
    refine ⟨(κ ≫ X.e.hom.hom)⁻¹, ?_⟩
    have h := X.lift_comp_q κ
    rw [← Category.assoc, show κ ≫ (lift X.zl X.e).hom.hom =
      lift (κ ≫ X.zl.hom.hom) (κ ≫ X.e.hom.hom) from by
        apply CartesianMonoidalCategory.hom_ext <;> simp,
      X.lift_comp_q_eq] at h
    rw [GrpObj.inv_comp, Category.assoc, Category.assoc]
    exact (eq_inv_of_mul_eq_one_left h).symm

theorem isCentral_zl : IsCentral X.zl :=
  (isCentral_iff_range_le_center X.zl).mpr (by rw [X.rangeι]; exact fun _ _ hx => hx.1)

theorem reductive : IsConnectedReductive X.H :=
  centralQuotientReductive k (G ⊗ X.Z.toGrp) X.H X.q _ X.product_reductive inferInstance
    inferInstance ((isCentral_iff_range_le_center _).mp (isCentral_lift X.zl X.e X.isCentral_zl))
    X.quotient

theorem subgroupMultiplication_eq :
    subgroupMultiplication X.z X.j = (β_ X.Z.X G.X).hom ≫ X.q.hom.hom := by
  have hβ : (β_ X.Z.X G.X).hom = lift (snd X.Z.X G.X) (fst X.Z.X G.X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hβ, X.lift_comp_q_eq]
  have hz : (fst X.Z.X G.X ≫ X.z.hom.hom : _ ⟶ X.H.X) ∈ (center X.H).carrier _ :=
    X.central _ (SubgroupFunctor.mem_range.mpr ⟨fst X.Z.X G.X, rfl⟩)
  exact (commute_of_mem_center hz _).eq

instance : Flat (subgroupMultiplication X.z X.j).left := by
  rw [subgroupMultiplication_eq, Over.comp_left]
  infer_instance

instance : Surjective (subgroupMultiplication X.z X.j).left := by
  rw [subgroupMultiplication_eq, Over.comp_left]
  infer_instance

instance : LocallyOfFinitePresentation (subgroupMultiplication X.z X.j).left := by
  rw [subgroupMultiplication_eq, Over.comp_left]
  infer_instance

theorem zl_comp_hom : X.zl ≫ θ.hom = X.zl := by
  apply Grp.hom_ext
  have h : X.zl.hom.hom ∈ (twistedCenter θ).carrier X.ZL.X := by
    rw [← X.rangeι]
    exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
  exact h.2

theorem zl_comp_inv : X.zl ≫ θ.inv = X.zl := by
  conv_lhs => rw [← X.zl_comp_hom]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem kernel_comp_eq_zero (φ : G ⊗ X.Z.toGrp ⟶ G ⊗ X.Z.toGrp)
    (hφ : lift X.zl X.e ≫ φ = lift X.zl X.e) : kernelι X.q ≫ φ ≫ X.q = 0 := by
  apply Grp.hom_ext
  change (kernelι X.q).hom.hom ≫ φ.hom.hom ≫ X.q.hom.hom = 1
  obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff (kernelι X.q).hom.hom).mp
    ((mem_range_kernelι_iff X.q _).mp
      (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩))
  rw [← hκ, Category.assoc, ← Category.assoc (lift X.zl X.e).hom.hom, ← Grp.comp_hom_hom, hφ]
  exact X.lift_comp_q κ

theorem hom_ext_q {K : GroupScheme (Spec (CommRingCat.of k))} {d d' : X.H ⟶ K}
    (h : X.q ≫ d = X.q ≫ d') : d = d' := by
  have := Flat.epi_of_flat_of_surjective X.q.hom.hom.left
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_epi X.q.hom.hom.left).mp
  exact congrArg (fun x => x.hom.hom.left) h

/-- `θ × 1` on `G × Z`. -/
def prodTwist (φ : G ⟶ G) : G ⊗ X.Z.toGrp ⟶ G ⊗ X.Z.toGrp :=
  lift (fst G X.Z.toGrp ≫ φ) (snd G X.Z.toGrp)

theorem lift_comp_prodTwist (φ : G ⟶ G) (hφ : X.zl ≫ φ = X.zl) :
    lift X.zl X.e ≫ X.prodTwist φ = lift X.zl X.e := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [prodTwist, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_fst_assoc, hφ, CartesianMonoidalCategory.lift_fst]
  · rw [prodTwist, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]

theorem prodTwist_comp (φ ψ : G ⟶ G) :
    X.prodTwist φ ≫ X.prodTwist ψ = X.prodTwist (φ ≫ ψ) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [prodTwist]
  · simp [prodTwist]

theorem prodTwist_id : X.prodTwist (𝟙 G) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [prodTwist]

theorem prodInl_prodTwist (φ : G ⟶ G) :
    prodInl G X.Z.toGrp ≫ X.prodTwist φ = φ ≫ prodInl G X.Z.toGrp := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prodTwist, lift_hom_fst, Grp.comp_hom_hom,
      ← Category.assoc, fst_hom_hom, ZExtensionPushout.prodInl_hom_fst,
      Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, prodTwist, lift_hom_snd, snd_hom_hom, ZExtensionPushout.prodInl_hom_snd, MonObj.comp_one]

theorem prodInr_prodTwist (φ : G ⟶ G) :
    prodInr G X.Z.toGrp ≫ X.prodTwist φ = prodInr G X.Z.toGrp := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodTwist, lift_hom_fst, Grp.comp_hom_hom,
      ← Category.assoc, fst_hom_hom, ZExtensionPushout.prodInr_hom_fst,
      MonObj.one_comp]
  · rw [Category.assoc, prodTwist, lift_hom_snd]
    rfl

/-- The descent of `φ × 1` to the enlargement, for `φ` fixing `Z_L`. -/
def descTwist (φ : G ⟶ G) (hφ : X.zl ≫ φ = X.zl) : X.H ⟶ X.H :=
  FpqcHomDescent.hom X.q (X.prodTwist φ ≫ X.q)
    (X.kernel_comp_eq_zero _ (X.lift_comp_prodTwist φ hφ))

@[reassoc]
theorem q_descTwist (φ : G ⟶ G) (hφ : X.zl ≫ φ = X.zl) :
    X.q ≫ X.descTwist φ hφ = X.prodTwist φ ≫ X.q :=
  FpqcHomDescent.fac _ _ _

/-- The automorphism of the enlargement induced by `θ × 1`. -/
def twist : X.H ≅ X.H where
  hom := X.descTwist θ.hom X.zl_comp_hom
  inv := X.descTwist θ.inv X.zl_comp_inv
  hom_inv_id := X.hom_ext_q (by
    rw [q_descTwist_assoc, q_descTwist, ← Category.assoc, prodTwist_comp,
      Iso.hom_inv_id, prodTwist_id, Category.id_comp, Category.comp_id])
  inv_hom_id := X.hom_ext_q (by
    rw [q_descTwist_assoc, q_descTwist, ← Category.assoc, prodTwist_comp,
      Iso.inv_hom_id, prodTwist_id, Category.id_comp, Category.comp_id])

theorem onGroup : X.j ≫ X.twist.hom = θ.hom ≫ X.j := by
  change (prodInl G X.Z.toGrp ≫ X.q) ≫ X.descTwist θ.hom X.zl_comp_hom = _
  rw [Category.assoc, q_descTwist, ← Category.assoc, prodInl_prodTwist, Category.assoc]
  rfl

theorem onCenter : X.z ≫ X.twist.hom = X.z := by
  change (prodInr G X.Z.toGrp ≫ X.q) ≫ X.descTwist θ.hom X.zl_comp_hom = _
  rw [Category.assoc, q_descTwist, ← Category.assoc, prodInr_prodTwist]
  rfl

section Image

variable {A K D : GroupScheme (Spec (CommRingCat.of k))}

/-- `a × 1 : A × Z ⟶ G × Z`. -/
def prodMap (a : A ⟶ G) : A ⊗ X.Z.toGrp ⟶ G ⊗ X.Z.toGrp :=
  lift (fst A X.Z.toGrp ≫ a) (snd A X.Z.toGrp)

theorem prodMap_hom_fst (a : A ⟶ G) :
    (X.prodMap a).hom.hom ≫ fst G.X X.Z.X = fst A.X X.Z.X ≫ a.hom.hom := by
  rw [prodMap, lift_hom_fst, Grp.comp_hom_hom, fst_hom_hom]

theorem prodInl_prodMap (a : A ⟶ G) :
    prodInl A X.Z.toGrp ≫ X.prodMap a = a ≫ prodInl G X.Z.toGrp := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, prodMap_hom_fst, ← Category.assoc,
      ZExtensionPushout.prodInl_hom_fst, ZExtensionPushout.prodInl_hom_fst, Category.id_comp,
      Category.comp_id]
  · rw [Category.assoc, Category.assoc, prodMap, lift_hom_snd, snd_hom_hom,
      ZExtensionPushout.prodInl_hom_snd, ZExtensionPushout.prodInl_hom_snd, MonObj.comp_one]

theorem prodInr_prodMap (a : A ⟶ G) :
    prodInr A X.Z.toGrp ≫ X.prodMap a = prodInr G X.Z.toGrp := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodMap_hom_fst, ← Category.assoc,
      ZExtensionPushout.prodInr_hom_fst, ZExtensionPushout.prodInr_hom_fst, MonObj.one_comp]
  · rw [Category.assoc, prodMap, lift_hom_snd, snd_hom_hom,
      ZExtensionPushout.prodInr_hom_snd, ZExtensionPushout.prodInr_hom_snd]

variable (a : A ⟶ G) (inc : D ⟶ X.H) (fac : A ⊗ X.Z.toGrp ⟶ D)
  (hfac : fac ≫ inc = X.prodMap a ≫ X.q)

include hfac in
theorem range_z_le : SubgroupFunctor.range X.z ≤ SubgroupFunctor.range inc := by
  intro U x hx
  obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  refine SubgroupFunctor.mem_range.mpr ⟨w ≫ (prodInr A X.Z.toGrp ≫ fac).hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, Category.assoc, hfac, ← Category.assoc,
    prodInr_prodMap]
  rfl

include hfac in
theorem range_le_comap_j :
    SubgroupFunctor.range a ≤ (SubgroupFunctor.range inc).comap X.j := by
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [SubgroupFunctor.mem_comap]
  refine SubgroupFunctor.mem_range.mpr ⟨y ≫ (prodInl A X.Z.toGrp ≫ fac).hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, Category.assoc, hfac, ← Category.assoc,
    prodInl_prodMap, Category.assoc, Grp.comp_hom_hom, ← Category.assoc]
  rfl

include hfac in
theorem twistedCenter_le_comap_j :
    twistedCenter θ ≤ (SubgroupFunctor.range inc).comap X.j := by
  intro U x hx
  rw [← X.rangeι] at hx
  obtain ⟨κ, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [SubgroupFunctor.mem_comap]
  have h := X.lift_comp_q κ
  rw [← Category.assoc, show κ ≫ (lift X.zl X.e).hom.hom =
    lift (κ ≫ X.zl.hom.hom) (κ ≫ X.e.hom.hom) from by
      apply CartesianMonoidalCategory.hom_ext <;> simp, X.lift_comp_q_eq] at h
  have hmem := ((SubgroupFunctor.range inc).carrier U).inv_mem
    (X.range_z_le a inc fac hfac U (SubgroupFunctor.mem_range.mpr ⟨κ ≫ X.e.hom.hom, rfl⟩))
  rw [← eq_inv_of_mul_eq_one_left h] at hmem
  exact hmem

include hfac in
theorem comap_q_le {K : GroupScheme (Spec (CommRingCat.of k))} (k' : K ⟶ G) [Mono k'.hom.hom]
    [Flat fac.hom.hom.left] [Surjective fac.hom.hom.left] [QuasiCompact fac.hom.hom.left]
    (ha : SubgroupFunctor.range a ≤ SubgroupFunctor.range k')
    (hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range k') :
    (SubgroupFunctor.range inc).comap X.q ≤
      (SubgroupFunctor.range k').comap (fst G X.Z.toGrp) := by
  intro U x hx
  rw [SubgroupFunctor.mem_comap] at hx ⊢
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
  let V : Over (Spec (CommRingCat.of k)) :=
    Over.mk (pullback.fst y.left fac.hom.hom.left ≫ U.hom)
  let p : V ⟶ U := Over.homMk (pullback.fst y.left fac.hom.hom.left) rfl
  let b : V ⟶ (A ⊗ X.Z.toGrp).X :=
    Over.homMk (pullback.snd y.left fac.hom.hom.left) (by
      rw [← Over.w fac.hom.hom, ← Category.assoc, ← pullback.condition,
        Category.assoc, Over.w y]
      rfl)
  have hp : p ≫ y = b ≫ fac.hom.hom := Over.OverMorphism.ext pullback.condition
  have : EffectiveEpi p.left := by
    change EffectiveEpi (pullback.fst y.left fac.hom.hom.left)
    infer_instance
  apply SubgroupFunctor.mem_range_of_comp_mem_range k' p
  have hs : fac.hom.hom ≫ inc.hom.hom = (X.prodMap a).hom.hom ≫ X.q.hom.hom :=
    congrArg (fun f => f.hom.hom) hfac
  have he : (p ≫ x) ≫ X.q.hom.hom = (b ≫ (X.prodMap a).hom.hom) ≫ X.q.hom.hom := by
    rw [Category.assoc, ← hy, ← Category.assoc, hp, Category.assoc, hs, Category.assoc]
  obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff ((p ≫ x)⁻¹ * (b ≫ (X.prodMap a).hom.hom))).mp (by
    rw [MonObj.mul_comp, GrpObj.inv_comp, he, inv_mul_cancel])
  have h1 := congrArg (· ≫ fst G.X X.Z.X) hκ
  simp only [Category.assoc, lift_hom_fst, MonObj.mul_comp, GrpObj.inv_comp,
    prodMap_hom_fst] at h1
  have h2 : p ≫ x ≫ fst G.X X.Z.X =
      (b ≫ fst A.X X.Z.X ≫ a.hom.hom) * (κ ≫ X.zl.hom.hom)⁻¹ :=
    eq_mul_inv_of_mul_eq (inv_mul_eq_iff_eq_mul.mp h1.symm).symm
  change p ≫ x ≫ fst G.X X.Z.X ∈ _
  rw [h2]
  exact ((SubgroupFunctor.range k').carrier V).mul_mem
    (ha V (SubgroupFunctor.mem_range.mpr ⟨b ≫ fst A.X X.Z.X, Category.assoc _ _ _⟩))
    (((SubgroupFunctor.range k').carrier V).inv_mem
      (hz V (SubgroupFunctor.mem_range.mpr ⟨κ, rfl⟩)))

include hfac in
theorem le_comap_q {K : GroupScheme (Spec (CommRingCat.of k))} (k' : K ⟶ G)
    (gen : SubgroupFunctor.range k' ≤ (SubgroupFunctor.range inc).comap X.j) :
    (SubgroupFunctor.range k').comap (fst G X.Z.toGrp) ≤
      (SubgroupFunctor.range inc).comap X.q := by
  intro U x hx
  rw [SubgroupFunctor.mem_comap] at hx ⊢
  have hx' : x = lift (x ≫ fst G.X X.Z.X) (x ≫ snd G.X X.Z.X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hx', X.lift_comp_q_eq]
  refine ((SubgroupFunctor.range inc).carrier U).mul_mem ?_ ?_
  · exact gen U hx
  · exact X.range_z_le a inc fac hfac U (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)

include hfac in
theorem comap_q_eq {K : GroupScheme (Spec (CommRingCat.of k))} (k' : K ⟶ G) [Mono k'.hom.hom]
    [Flat fac.hom.hom.left] [Surjective fac.hom.hom.left] [QuasiCompact fac.hom.hom.left]
    (ha : SubgroupFunctor.range a ≤ SubgroupFunctor.range k')
    (hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range k')
    (gen : SubgroupFunctor.range k' ≤ (SubgroupFunctor.range inc).comap X.j) :
    (SubgroupFunctor.range inc).comap X.q = (SubgroupFunctor.range k').comap (fst G X.Z.toGrp) :=
  le_antisymm (X.comap_q_le a inc fac hfac k' ha hz) (X.le_comap_q a inc fac hfac k' gen)

include hfac in
theorem comap_j_eq {K : GroupScheme (Spec (CommRingCat.of k))} (k' : K ⟶ G) [Mono k'.hom.hom]
    [Flat fac.hom.hom.left] [Surjective fac.hom.hom.left] [QuasiCompact fac.hom.hom.left]
    (ha : SubgroupFunctor.range a ≤ SubgroupFunctor.range k')
    (hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range k')
    (gen : SubgroupFunctor.range k' ≤ (SubgroupFunctor.range inc).comap X.j) :
    (SubgroupFunctor.range inc).comap X.j = SubgroupFunctor.range k' := by
  refine le_antisymm ?_ gen
  intro U g hg
  rw [SubgroupFunctor.mem_comap] at hg
  have h : g ≫ (prodInl G X.Z.toGrp).hom.hom ∈ ((SubgroupFunctor.range inc).comap X.q).carrier U := by
    rw [SubgroupFunctor.mem_comap, Category.assoc, ← Grp.comp_hom_hom]
    exact hg
  have h2 := X.comap_q_le a inc fac hfac k' ha hz U h
  rw [SubgroupFunctor.mem_comap, Category.assoc, fst_hom_hom, ZExtensionPushout.prodInl_hom_fst,
    Category.comp_id] at h2
  exact h2

end Image

section TorusImage

variable {T₀ : CommGroupScheme (Spec (CommRingCat.of k))} (t₀ : T₀.toGrp ⟶ G)

/-- The homomorphism `T₀ × Z ⟶ H`. -/
def torusMap : T₀.toGrp ⊗ X.Z.toGrp ⟶ X.H := X.prodMap t₀ ≫ X.q

variable (hT₀ : IsTorus T₀.toGrp)

include hT₀ in
theorem torusMap_source_reductive : IsConnectedReductive (T₀.toGrp ⊗ X.Z.toGrp) :=
  (hT₀.tensor X.torus).isConnectedReductive_of_fieldSplitting

include hT₀ in
theorem torusMap_quasiCompact : QuasiCompact (X.torusMap t₀).hom.hom.left := by
  have := (X.torusMap_source_reductive hT₀).isAffineHom
  exact HomImage.quasiCompact_hom _

include hT₀ in
theorem torusImage_isTorus' :
    haveI := X.torusMap_quasiCompact t₀ hT₀
    IsTorus (SchematicImage.image (X.torusMap t₀)) := by
  have := (X.torusMap_source_reductive hT₀).isAffineHom
  exact IsTorus.isTorus_schematicImage (hT₀.tensor X.torus) (X.torusMap t₀)

/-- The image of `T₀ × Z` in the enlargement, a torus. -/
def torusImage : CommGroupScheme (Spec (CommRingCat.of k)) :=
  haveI := X.torusMap_quasiCompact t₀ hT₀
  { toGrp := SchematicImage.image (X.torusMap t₀)
    comm := (X.torusImage_isTorus' t₀ hT₀).isCommMonObj }

theorem torusImage_isTorus : IsTorus (X.torusImage t₀ hT₀).toGrp :=
  X.torusImage_isTorus' t₀ hT₀

/-- The inclusion of the image torus. -/
def torusImageι : (X.torusImage t₀ hT₀).toGrp ⟶ X.H :=
  haveI := X.torusMap_quasiCompact t₀ hT₀
  SchematicImage.inclusion (X.torusMap t₀)

/-- The projection onto the image torus. -/
def torusImageπ : T₀.toGrp ⊗ X.Z.toGrp ⟶ (X.torusImage t₀ hT₀).toGrp :=
  haveI := X.torusMap_quasiCompact t₀ hT₀
  SchematicImage.projection (X.torusMap t₀)

theorem torusImageπ_ι : X.torusImageπ t₀ hT₀ ≫ X.torusImageι t₀ hT₀ = X.prodMap t₀ ≫ X.q :=
  haveI := X.torusMap_quasiCompact t₀ hT₀
  SchematicImage.projection_inclusion (X.torusMap t₀)

theorem torusImageι_closed : IsClosedSubgroup (X.torusImageι t₀ hT₀) := by
  have := (X.torusMap_source_reductive hT₀).isAffineHom
  exact HomImage.isClosedSubgroup_inclusion (X.torusMap t₀)

instance torusImageπ_flat : Flat (X.torusImageπ t₀ hT₀).hom.hom.left := by
  have hE := X.torusMap_source_reductive hT₀
  have := hE.smooth
  have := hE.isAffineHom
  have := hE.connectedSpace
  have : GeometricallyIntegral (T₀.toGrp ⊗ X.Z.toGrp).X.hom :=
    smoothConnectedAffineGeometry.1 k _ inferInstance inferInstance inferInstance
  exact HomImage.flat_projection (X.torusMap t₀)

instance torusImageπ_surjective : Surjective (X.torusImageπ t₀ hT₀).hom.hom.left := by
  have hE := X.torusMap_source_reductive hT₀
  have := hE.smooth
  have := hE.isAffineHom
  have := hE.connectedSpace
  have : GeometricallyIntegral (T₀.toGrp ⊗ X.Z.toGrp).X.hom :=
    smoothConnectedAffineGeometry.1 k _ inferInstance inferInstance inferInstance
  exact HomImage.surjective_projection (X.torusMap t₀)

instance torusImageπ_quasiCompact : QuasiCompact (X.torusImageπ t₀ hT₀).hom.hom.left :=
  haveI := X.torusMap_quasiCompact t₀ hT₀
  SchematicImage.instSchematicImage11 (X.torusMap t₀)

instance torusImageι_mono : Mono (X.torusImageι t₀ hT₀).hom.hom :=
  (X.torusImageι_closed t₀ hT₀).mono_overHom

theorem range_le_torusImage : SubgroupFunctor.range t₀ ≤
    (SubgroupFunctor.range (X.torusImageι t₀ hT₀)).comap X.j :=
  X.range_le_comap_j t₀ _ _ (X.torusImageπ_ι t₀ hT₀)

variable (ht₀ : IsMaximalTorus t₀)

include ht₀ in
theorem range_zl_le_maximalTorus : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range t₀ := by
  rw [← maximalTorusCentralizer k G hG T₀ t₀ ht₀, X.rangeι]
  exact fun _ _ hg V a t => hg.1 V a (t ≫ t₀.hom.hom)

include ht₀ in
theorem torusImage_comap_j :
    (SubgroupFunctor.range (X.torusImageι t₀ hT₀)).comap X.j = SubgroupFunctor.range t₀ := by
  have : Mono t₀.hom.hom := ht₀.2.1.mono_overHom
  exact X.comap_j_eq t₀ _ _ (X.torusImageπ_ι t₀ hT₀) t₀ le_rfl (X.range_zl_le_maximalTorus t₀ ht₀)
    (X.range_le_torusImage t₀ hT₀)

include ht₀ in
theorem torusImage_comap_q :
    (SubgroupFunctor.range (X.torusImageι t₀ hT₀)).comap X.q =
      (SubgroupFunctor.range t₀).comap (fst G X.Z.toGrp) := by
  have : Mono t₀.hom.hom := ht₀.2.1.mono_overHom
  exact X.comap_q_eq t₀ _ _ (X.torusImageπ_ι t₀ hT₀) t₀ le_rfl (X.range_zl_le_maximalTorus t₀ ht₀)
    (X.range_le_torusImage t₀ hT₀)

/-- The inclusion `T₀ ⟶ T₀ × Z ⟶ T_H`. -/
def torusIncl : T₀.toGrp ⟶ (X.torusImage t₀ hT₀).toGrp :=
  prodInl T₀.toGrp X.Z.toGrp ≫ X.torusImageπ t₀ hT₀

theorem torusIncl_spec : X.torusIncl t₀ hT₀ ≫ X.torusImageι t₀ hT₀ = t₀ ≫ X.j := by
  rw [torusIncl, Category.assoc, torusImageπ_ι, ← Category.assoc, prodInl_prodMap,
    Category.assoc]
  rfl

include ht₀ in
/-- Every point of the enlargement centralizing the image torus lies in it. -/
theorem torusCentralizer_torusImage_le :
    torusCentralizer (X.torusImageι t₀ hT₀) ≤ SubgroupFunctor.range (X.torusImageι t₀ hT₀) := by
  intro U h hh
  let V : Over (Spec (CommRingCat.of k)) :=
    Over.mk (pullback.fst h.left X.q.hom.hom.left ≫ U.hom)
  let p : V ⟶ U := Over.homMk (pullback.fst h.left X.q.hom.hom.left) rfl
  let b : V ⟶ (G ⊗ X.Z.toGrp).X :=
    Over.homMk (pullback.snd h.left X.q.hom.hom.left) (by
      rw [← Over.w X.q.hom.hom, ← Category.assoc, ← pullback.condition,
        Category.assoc, Over.w h]
      rfl)
  have hp : p ≫ h = b ≫ X.q.hom.hom := Over.OverMorphism.ext pullback.condition
  have : EffectiveEpi p.left := by
    change EffectiveEpi (pullback.fst h.left X.q.hom.hom.left)
    infer_instance
  apply SubgroupFunctor.mem_range_of_comp_mem_range (X.torusImageι t₀ hT₀) p
  rw [hp]
  have hb : b ∈ ((SubgroupFunctor.range t₀).comap (fst G X.Z.toGrp)).carrier V := by
    rw [SubgroupFunctor.mem_comap, ← maximalTorusCentralizer k G hG T₀ t₀ ht₀]
    intro W c s
    let g : W ⟶ G.X := c ≫ b ≫ (fst G X.Z.toGrp).hom.hom
    let w : W ⟶ X.Z.X := c ≫ b ≫ (snd G X.Z.toGrp).hom.hom
    have hcb : c ≫ b = lift g w := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [g, w]
    have e1 : (g ≫ X.j.hom.hom) * (w ≫ X.z.hom.hom) = c ≫ b ≫ X.q.hom.hom := by
      rw [← X.lift_comp_q_eq, ← hcb, Category.assoc]
    have e2 : s ≫ t₀.hom.hom ≫ X.j.hom.hom =
        (s ≫ (X.torusIncl t₀ hT₀).hom.hom) ≫ (X.torusImageι t₀ hT₀).hom.hom := by
      simp only [Category.assoc, ← Grp.comp_hom_hom, torusIncl_spec]
    have h1 : Commute ((g ≫ X.j.hom.hom) * (w ≫ X.z.hom.hom))
        (s ≫ t₀.hom.hom ≫ X.j.hom.hom) := by
      have := hh W (c ≫ p) (s ≫ (X.torusIncl t₀ hT₀).hom.hom)
      rw [Category.assoc, hp] at this
      rw [e1, e2]
      exact this
    have h2 : Commute (w ≫ X.z.hom.hom) (s ≫ t₀.hom.hom ≫ X.j.hom.hom) := by
      have := X.central W (SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩) W (𝟙 W)
        (s ≫ t₀.hom.hom ≫ X.j.hom.hom)
      simpa only [Category.id_comp] using this
    have h3 : Commute (g ≫ X.j.hom.hom) (s ≫ t₀.hom.hom ≫ X.j.hom.hom) := by
      have := h1.mul_left h2.inv_left
      rwa [mul_inv_cancel_right] at this
    apply (commute_iff_eq _ _).mpr
    apply (cancel_mono X.j.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp]
    simpa only [g, Category.assoc] using h3.eq
  rw [← X.torusImage_comap_q t₀ hT₀ ht₀] at hb
  exact hb

include ht₀ in
/-- The image torus is its own torus centralizer. -/
theorem torusCentralizer_torusImage :
    torusCentralizer (X.torusImageι t₀ hT₀) = SubgroupFunctor.range (X.torusImageι t₀ hT₀) :=
  le_antisymm (X.torusCentralizer_torusImage_le t₀ hT₀ ht₀)
    (Langlands.GroupScheme.range_le_torusCentralizer _)

include ht₀ in
/-- The image torus is a maximal torus of the enlargement. -/
theorem torusImage_isMaximalTorus : IsMaximalTorus (X.torusImageι t₀ hT₀) :=
  isMaximalTorus_of_torusCentralizer_eq (X.torusImage_isTorus t₀ hT₀)
    (X.torusImageι_closed t₀ hT₀) (X.torusCentralizer_torusImage t₀ hT₀ ht₀)

end TorusImage

section SubImage

variable {A : GroupScheme (Spec (CommRingCat.of k))} (a : A ⟶ G)

theorem prodMap_hom_snd :
    (X.prodMap a).hom.hom ≫ snd G.X X.Z.X = snd A.X X.Z.X := by
  rw [prodMap, lift_hom_snd, snd_hom_hom]

theorem mono_prodMap [Mono a.hom.hom] : Mono (X.prodMap a).hom.hom := by
  constructor
  intro W u v huv
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono a.hom.hom).mp
    have := congrArg (· ≫ fst G.X X.Z.X) huv
    simpa only [Category.assoc, prodMap_hom_fst] using this
  · have := congrArg (· ≫ snd G.X X.Z.X) huv
    simpa only [Category.assoc, prodMap_hom_snd] using this

variable (hA : IsConnectedReductive A)

include hA in
theorem subMap_source_reductive : IsConnectedReductive (A ⊗ X.Z.toGrp) :=
  (directProductReductive k A X.Z.toGrp).2.1 hA X.torus.isConnectedReductive_of_fieldSplitting

include hA in
theorem subMap_quasiCompact : QuasiCompact (X.prodMap a ≫ X.q).hom.hom.left := by
  have := (X.subMap_source_reductive hA).isAffineHom
  exact HomImage.quasiCompact_hom _

/-- The image of `A × Z` in the enlargement. -/
def subImage : GroupScheme (Spec (CommRingCat.of k)) :=
  haveI := X.subMap_quasiCompact a hA
  SchematicImage.image (X.prodMap a ≫ X.q)

/-- The inclusion of the image of `A × Z`. -/
def subImageι : X.subImage a hA ⟶ X.H :=
  haveI := X.subMap_quasiCompact a hA
  SchematicImage.inclusion (X.prodMap a ≫ X.q)

/-- The projection of `A × Z` onto its image. -/
def subImageπ : A ⊗ X.Z.toGrp ⟶ X.subImage a hA :=
  haveI := X.subMap_quasiCompact a hA
  SchematicImage.projection (X.prodMap a ≫ X.q)

theorem subImageπ_ι : X.subImageπ a hA ≫ X.subImageι a hA = X.prodMap a ≫ X.q :=
  haveI := X.subMap_quasiCompact a hA
  SchematicImage.projection_inclusion (X.prodMap a ≫ X.q)

theorem subImageι_closed : IsClosedSubgroup (X.subImageι a hA) := by
  have := (X.subMap_source_reductive hA).isAffineHom
  exact HomImage.isClosedSubgroup_inclusion (X.prodMap a ≫ X.q)

instance subImageι_mono : Mono (X.subImageι a hA).hom.hom :=
  (X.subImageι_closed a hA).mono_overHom

instance subImage_affine : IsAffineHom (X.subImage a hA).X.hom :=
  haveI := X.subMap_quasiCompact a hA
  SchematicImage.instSchematicImage10 (X.prodMap a ≫ X.q)

instance subImage_lft : LocallyOfFiniteType (X.subImage a hA).X.hom := by
  have := (X.subMap_source_reductive hA).isAffineHom
  exact HomImage.locallyOfFiniteType_image (X.prodMap a ≫ X.q)

instance subImageπ_flat : Flat (X.subImageπ a hA).hom.hom.left := by
  have hE := X.subMap_source_reductive hA
  have := hE.smooth
  have := hE.isAffineHom
  have := hE.connectedSpace
  have : GeometricallyIntegral (A ⊗ X.Z.toGrp).X.hom :=
    smoothConnectedAffineGeometry.1 k _ inferInstance inferInstance inferInstance
  exact HomImage.flat_projection (X.prodMap a ≫ X.q)

instance subImageπ_surjective : Surjective (X.subImageπ a hA).hom.hom.left := by
  have hE := X.subMap_source_reductive hA
  have := hE.smooth
  have := hE.isAffineHom
  have := hE.connectedSpace
  have : GeometricallyIntegral (A ⊗ X.Z.toGrp).X.hom :=
    smoothConnectedAffineGeometry.1 k _ inferInstance inferInstance inferInstance
  exact HomImage.surjective_projection (X.prodMap a ≫ X.q)

instance subImageπ_quasiCompact : QuasiCompact (X.subImageπ a hA).hom.hom.left :=
  haveI := X.subMap_quasiCompact a hA
  SchematicImage.instSchematicImage11 (X.prodMap a ≫ X.q)

instance subImageπ_lfp : LocallyOfFinitePresentation (X.subImageπ a hA).hom.hom.left := by
  have hE := X.subMap_source_reductive hA
  have := hE.smooth
  have := hE.isAffineHom
  exact HomImage.locallyOfFinitePresentation_projection (X.prodMap a ≫ X.q)

/-- The kernel of `A × Z ⟶ H` is central when `A ⟶ G` is a monomorphism. -/
theorem kernel_subImageπ_le_center [Mono a.hom.hom] :
    SubgroupFunctor.range (kernelι (X.subImageπ a hA)) ≤ center (A ⊗ X.Z.toGrp) := by
  intro U x hx
  rw [mem_range_kernelι_iff] at hx
  have h1 : (x ≫ (X.prodMap a).hom.hom) ≫ X.q.hom.hom = 1 := by
    have hs : (X.subImageπ a hA).hom.hom ≫ (X.subImageι a hA).hom.hom =
        (X.prodMap a).hom.hom ≫ X.q.hom.hom :=
      congrArg (fun f => f.hom.hom) (X.subImageπ_ι a hA)
    rw [Category.assoc, ← hs, ← Category.assoc, hx, MonObj.one_comp]
  obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff _).mp h1
  have hc : (x ≫ (X.prodMap a).hom.hom) ∈ (center (G ⊗ X.Z.toGrp)).carrier U :=
    (isCentral_iff_range_le_center _).mp (isCentral_lift X.zl X.e X.isCentral_zl) U
      (SubgroupFunctor.mem_range.mpr ⟨κ, hκ⟩)
  intro V c y
  have h2 := (hc V c (y ≫ (X.prodMap a).hom.hom)).eq
  have h3 := congrArg (· ≫ fst G.X X.Z.X) h2
  simp only [MonObj.mul_comp, Category.assoc, prodMap_hom_fst] at h3
  show _ * _ = _ * _
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonObj.mul_comp, MonObj.mul_comp]
    apply (cancel_mono a.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp]
    simpa only [Category.assoc] using h3
  · rw [MonObj.mul_comp, MonObj.mul_comp]
    exact mul_comm _ _

theorem subImage_reductive [Mono a.hom.hom] : IsConnectedReductive (X.subImage a hA) :=
  centralQuotientReductive k (A ⊗ X.Z.toGrp) (X.subImage a hA) (X.subImageπ a hA) _
    (X.subMap_source_reductive hA) inferInstance inferInstance
    (X.kernel_subImageπ_le_center a hA) ⟨inferInstance, inferInstance, inferInstance, rfl⟩

end SubImage

section SPart

variable {T₀ : CommGroupScheme (Spec (CommRingCat.of k))} (t₀ : T₀.toGrp ⟶ G)
  (hT₀ : IsTorus T₀.toGrp)

instance torusImageπ_lfp : LocallyOfFinitePresentation (X.torusImageπ t₀ hT₀).hom.hom.left := by
  have hE := X.torusMap_source_reductive hT₀
  have := hE.smooth
  have := hE.isAffineHom
  exact HomImage.locallyOfFinitePresentation_projection (X.torusMap t₀)

instance torusImage_affine : IsAffineHom (X.torusImage t₀ hT₀).toGrp.X.hom :=
  (X.torusImage_isTorus t₀ hT₀).isConnectedReductive_of_fieldSplitting.isAffineHom

theorem lift_prodMap {B : GroupScheme (Spec (CommRingCat.of k))} (φ : B ⟶ G)
    {U : Over (Spec (CommRingCat.of k))} (u : U ⟶ B.X) (y : U ⟶ X.Z.X) :
    lift u y ≫ (X.prodMap φ).hom.hom = lift (u ≫ φ.hom.hom) y := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, X.prodMap_hom_fst φ, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, X.prodMap_hom_snd φ, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]

theorem lift_prodMap_q {B : GroupScheme (Spec (CommRingCat.of k))} (φ : B ⟶ G)
    {U : Over (Spec (CommRingCat.of k))} (u : U ⟶ B.X) (y : U ⟶ X.Z.X) :
    lift u y ≫ (X.prodMap φ ≫ X.q).hom.hom =
      (u ≫ φ.hom.hom ≫ X.j.hom.hom : U ⟶ X.H.X) * (y ≫ X.z.hom.hom : U ⟶ X.H.X) := by
  rw [Grp.comp_hom_hom, ← Category.assoc, X.lift_prodMap, X.lift_comp_q_eq, Category.assoc]

variable {S₀ : CommGroupScheme (Spec (CommRingCat.of k))} (hS₀ : IsTorus S₀.toGrp)
  (f₀ : S₀.toGrp ⟶ T₀.toGrp)

/-- The homomorphism `S₀ × Z ⟶ T_H` induced by `f₀ : S₀ ⟶ T₀`. -/
def sMap : S₀.toGrp ⊗ X.Z.toGrp ⟶ (X.torusImage t₀ hT₀).toGrp :=
  lift (fst S₀.toGrp X.Z.toGrp ≫ f₀) (snd S₀.toGrp X.Z.toGrp) ≫ X.torusImageπ t₀ hT₀

theorem lift_sMap_ι {U : Over (Spec (CommRingCat.of k))} (u : U ⟶ S₀.toGrp.X)
    (y : U ⟶ X.Z.X) :
    lift u y ≫ (X.sMap t₀ hT₀ f₀ ≫ X.torusImageι t₀ hT₀).hom.hom =
      (u ≫ f₀.hom.hom ≫ t₀.hom.hom ≫ X.j.hom.hom : U ⟶ X.H.X) *
        (y ≫ X.z.hom.hom : U ⟶ X.H.X) := by
  have h : lift u y ≫ (lift (fst S₀.toGrp X.Z.toGrp ≫ f₀) (snd S₀.toGrp X.Z.toGrp)).hom.hom =
      lift (u ≫ f₀.hom.hom) y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_hom_fst, Grp.comp_hom_hom, fst_hom_hom, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, lift_hom_snd, snd_hom_hom, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd]
  rw [sMap, Category.assoc, torusImageπ_ι, Grp.comp_hom_hom, ← Category.assoc, h,
    X.lift_prodMap_q, Category.assoc]

include hS₀ in
theorem sMap_quasiCompact : QuasiCompact (X.sMap t₀ hT₀ f₀).hom.hom.left := by
  have := (hS₀.tensor X.torus).isConnectedReductive_of_fieldSplitting.isAffineHom
  exact HomImage.quasiCompact_hom _

include hS₀ in
theorem sImage_isTorus' :
    haveI := X.sMap_quasiCompact t₀ hT₀ hS₀ f₀
    IsTorus (SchematicImage.image (X.sMap t₀ hT₀ f₀)) := by
  have := (hS₀.tensor X.torus).isConnectedReductive_of_fieldSplitting.isAffineHom
  exact IsTorus.isTorus_schematicImage (hS₀.tensor X.torus) (X.sMap t₀ hT₀ f₀)

/-- The image of `S₀ × Z` in the image torus, a torus. -/
def sImage : CommGroupScheme (Spec (CommRingCat.of k)) :=
  haveI := X.sMap_quasiCompact t₀ hT₀ hS₀ f₀
  { toGrp := SchematicImage.image (X.sMap t₀ hT₀ f₀)
    comm := (X.sImage_isTorus' t₀ hT₀ hS₀ f₀).isCommMonObj }

theorem sImage_isTorus : IsTorus (X.sImage t₀ hT₀ hS₀ f₀).toGrp :=
  X.sImage_isTorus' t₀ hT₀ hS₀ f₀

/-- The inclusion of the image of `S₀ × Z` in the image torus. -/
def sImageι : (X.sImage t₀ hT₀ hS₀ f₀).toGrp ⟶ (X.torusImage t₀ hT₀).toGrp :=
  haveI := X.sMap_quasiCompact t₀ hT₀ hS₀ f₀
  SchematicImage.inclusion (X.sMap t₀ hT₀ f₀)

/-- The projection of `S₀ × Z` onto its image. -/
def sImageπ : S₀.toGrp ⊗ X.Z.toGrp ⟶ (X.sImage t₀ hT₀ hS₀ f₀).toGrp :=
  haveI := X.sMap_quasiCompact t₀ hT₀ hS₀ f₀
  SchematicImage.projection (X.sMap t₀ hT₀ f₀)

theorem sImageπ_ι : X.sImageπ t₀ hT₀ hS₀ f₀ ≫ X.sImageι t₀ hT₀ hS₀ f₀ = X.sMap t₀ hT₀ f₀ :=
  haveI := X.sMap_quasiCompact t₀ hT₀ hS₀ f₀
  SchematicImage.projection_inclusion (X.sMap t₀ hT₀ f₀)

theorem sImageι_closed : IsClosedSubgroup (X.sImageι t₀ hT₀ hS₀ f₀) := by
  have := (hS₀.tensor X.torus).isConnectedReductive_of_fieldSplitting.isAffineHom
  exact HomImage.isClosedSubgroup_inclusion (X.sMap t₀ hT₀ f₀)

instance sImageι_mono : Mono (X.sImageι t₀ hT₀ hS₀ f₀).hom.hom :=
  (X.sImageι_closed t₀ hT₀ hS₀ f₀).mono_overHom

variable {A : GroupScheme (Spec (CommRingCat.of k))} (a : A ⟶ G) (hA : IsConnectedReductive A)
  (s₁ : S₀.toGrp ⟶ A) (hf₀ : f₀ ≫ t₀ = s₁ ≫ a)

include hf₀ in
theorem range_sImageι_le :
    SubgroupFunctor.range (X.sImageι t₀ hT₀ hS₀ f₀) ≤
      (SubgroupFunctor.range (X.subImageι a hA)).comap (X.torusImageι t₀ hT₀) := by
  have hf₀' : f₀.hom.hom ≫ t₀.hom.hom = s₁.hom.hom ≫ a.hom.hom := by
    rw [← Grp.comp_hom_hom, hf₀, Grp.comp_hom_hom]
  have hs : (X.subImageπ a hA).hom.hom ≫ (X.subImageι a hA).hom.hom =
      (X.prodMap a ≫ X.q).hom.hom :=
    congrArg (fun f => f.hom.hom) (X.subImageπ_ι a hA)
  have key : SubgroupFunctor.range (X.sMap t₀ hT₀ f₀ ≫ X.torusImageι t₀ hT₀) ≤
      SubgroupFunctor.range (X.subImageι a hA) := by
    intro W u hu
    obtain ⟨c, rfl⟩ := SubgroupFunctor.mem_range.mp hu
    refine SubgroupFunctor.mem_range.mpr
      ⟨lift (c ≫ fst S₀.toGrp.X X.Z.X ≫ s₁.hom.hom) (c ≫ snd S₀.toGrp.X X.Z.X) ≫
        (X.subImageπ a hA).hom.hom, ?_⟩
    have hc : c = lift (c ≫ fst S₀.toGrp.X X.Z.X) (c ≫ snd S₀.toGrp.X X.Z.X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, hs, X.lift_prodMap_q]
    conv_rhs => rw [hc, X.lift_sMap_ι]
    simp only [Category.assoc]
    rw [reassoc_of% hf₀']
  have hdom : IsSchemeTheoreticallyDominant (X.sImageπ t₀ hT₀ hS₀ f₀).hom.hom.left := by
    have := X.sMap_quasiCompact t₀ hT₀ hS₀ f₀
    exact SchematicImage.instSchematicImage12 (X.sMap t₀ hT₀ f₀)
  have key' : SubgroupFunctor.range (X.sImageι t₀ hT₀ hS₀ f₀ ≫ X.torusImageι t₀ hT₀) ≤
      SubgroupFunctor.range (X.subImageι a hA) := by
    rw [← SubgroupFunctor.range_comp_le_iff_of_isSchemeTheoreticallyDominant
      (X.sImageπ t₀ hT₀ hS₀ f₀) _ _ (X.subImageι_closed a hA), ← Category.assoc, sImageπ_ι]
    exact key
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [SubgroupFunctor.mem_comap, Category.assoc, ← Grp.comp_hom_hom]
  exact key' U (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)

variable [Mono a.hom.hom] (hs₁ : IsMaximalTorus s₁)

include hf₀ hs₁ in
theorem comap_le_range_sImageι :
    (SubgroupFunctor.range (X.subImageι a hA)).comap (X.torusImageι t₀ hT₀) ≤
      SubgroupFunctor.range (X.sImageι t₀ hT₀ hS₀ f₀) := by
  have hf₀' : f₀.hom.hom ≫ t₀.hom.hom = s₁.hom.hom ≫ a.hom.hom := by
    rw [← Grp.comp_hom_hom, hf₀, Grp.comp_hom_hom]
  have hs : (X.subImageπ a hA).hom.hom ≫ (X.subImageι a hA).hom.hom =
      (X.prodMap a ≫ X.q).hom.hom :=
    congrArg (fun f => f.hom.hom) (X.subImageπ_ι a hA)
  intro U x hx
  rw [SubgroupFunctor.mem_comap] at hx
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
  let π := (X.subImageπ a hA).hom.hom
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (pullback.fst y.left π.left ≫ U.hom)
  let p : V ⟶ U := Over.homMk (pullback.fst y.left π.left) rfl
  let b : V ⟶ (A ⊗ X.Z.toGrp).X :=
    Over.homMk (pullback.snd y.left π.left) (by
      rw [← Over.w π, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w y]
      rfl)
  have hp : p ≫ y = b ≫ π := Over.OverMorphism.ext pullback.condition
  have : EffectiveEpi p.left := by
    change EffectiveEpi (pullback.fst y.left π.left)
    infer_instance
  apply SubgroupFunctor.mem_range_of_comp_mem_range (X.sImageι t₀ hT₀ hS₀ f₀) p
  let g : V ⟶ A.X := b ≫ fst A.X X.Z.X
  let w' : V ⟶ X.Z.X := b ≫ snd A.X X.Z.X
  have hx' : ∀ {W : Over (Spec (CommRingCat.of k))} (c : W ⟶ V),
      c ≫ p ≫ x ≫ (X.torusImageι t₀ hT₀).hom.hom =
        ((c ≫ g) ≫ a.hom.hom ≫ X.j.hom.hom : W ⟶ X.H.X) *
          ((c ≫ w') ≫ X.z.hom.hom : W ⟶ X.H.X) := by
    intro W c
    have hcb : c ≫ b = lift (c ≫ g) (c ≫ w') := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [g, w']
    calc c ≫ p ≫ x ≫ (X.torusImageι t₀ hT₀).hom.hom
        = c ≫ p ≫ y ≫ (X.subImageι a hA).hom.hom := by rw [hy]
      _ = (c ≫ b) ≫ π ≫ (X.subImageι a hA).hom.hom := by
          rw [reassoc_of% hp, Category.assoc]
      _ = lift (c ≫ g) (c ≫ w') ≫ (X.prodMap a ≫ X.q).hom.hom := by rw [hs, hcb]
      _ = _ := X.lift_prodMap_q a _ _
  have hg : g ∈ (torusCentralizer s₁).carrier V := by
    intro W c s
    have e2 : s ≫ s₁.hom.hom ≫ a.hom.hom ≫ X.j.hom.hom =
        (s ≫ (f₀ ≫ X.torusIncl t₀ hT₀).hom.hom) ≫ (X.torusImageι t₀ hT₀).hom.hom := by
      have h := congrArg (fun f => f.hom.hom) (X.torusIncl_spec t₀ hT₀)
      simp only [Grp.comp_hom_hom] at h ⊢
      rw [Category.assoc, Category.assoc, h, reassoc_of% hf₀']
    have e1 : c ≫ p ≫ x ≫ (X.torusImageι t₀ hT₀).hom.hom =
        (c ≫ p ≫ x) ≫ (X.torusImageι t₀ hT₀).hom.hom := by
      simp only [Category.assoc]
    have h1 : Commute (((c ≫ g) ≫ a.hom.hom ≫ X.j.hom.hom : W ⟶ X.H.X) *
        ((c ≫ w') ≫ X.z.hom.hom : W ⟶ X.H.X)) (s ≫ s₁.hom.hom ≫ a.hom.hom ≫ X.j.hom.hom) := by
      rw [← hx' c, e1, e2, commute_iff_eq, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
    have h2 : Commute ((c ≫ w') ≫ X.z.hom.hom) (s ≫ s₁.hom.hom ≫ a.hom.hom ≫ X.j.hom.hom) := by
      have := X.central W (SubgroupFunctor.mem_range.mpr ⟨c ≫ w', rfl⟩) W (𝟙 W)
        (s ≫ s₁.hom.hom ≫ a.hom.hom ≫ X.j.hom.hom)
      simpa only [Category.id_comp] using this
    have h3 : Commute ((c ≫ g) ≫ a.hom.hom ≫ X.j.hom.hom)
        (s ≫ s₁.hom.hom ≫ a.hom.hom ≫ X.j.hom.hom) := by
      have := h1.mul_left h2.inv_left
      rwa [mul_inv_cancel_right] at this
    apply (commute_iff_eq _ _).mpr
    apply (cancel_mono a.hom.hom).mp
    apply (cancel_mono X.j.hom.hom).mp
    simp only [MonObj.mul_comp, Category.assoc]
    simpa only [Category.assoc] using h3.eq
  rw [maximalTorusCentralizer k A hA S₀ s₁ hs₁] at hg
  obtain ⟨y₁, hy₁⟩ := SubgroupFunctor.mem_range.mp hg
  refine SubgroupFunctor.mem_range.mpr ⟨lift y₁ w' ≫ (X.sImageπ t₀ hT₀ hS₀ f₀).hom.hom, ?_⟩
  apply (cancel_mono (X.torusImageι t₀ hT₀).hom.hom).mp
  have hs' : (X.sImageπ t₀ hT₀ hS₀ f₀).hom.hom ≫ (X.sImageι t₀ hT₀ hS₀ f₀).hom.hom ≫
      (X.torusImageι t₀ hT₀).hom.hom = (X.sMap t₀ hT₀ f₀ ≫ X.torusImageι t₀ hT₀).hom.hom := by
    rw [← X.sImageπ_ι t₀ hT₀ hS₀ f₀]
    simp only [Grp.comp_hom_hom, Category.assoc]
  have h0 := hx' (𝟙 V)
  simp only [Category.id_comp] at h0
  simp only [Category.assoc]
  rw [hs', X.lift_sMap_ι, reassoc_of% hf₀', ← Category.assoc y₁, hy₁, h0]

include hf₀ hs₁ in
/-- The image of `S₀ × Z` is the intersection of the image torus with the image of `A × Z`. -/
theorem range_sImageι :
    SubgroupFunctor.range (X.sImageι t₀ hT₀ hS₀ f₀) =
      (SubgroupFunctor.range (X.subImageι a hA)).comap (X.torusImageι t₀ hT₀) :=
  le_antisymm (X.range_sImageι_le t₀ hT₀ hS₀ f₀ a hA s₁ hf₀)
    (X.comap_le_range_sImageι t₀ hT₀ hS₀ f₀ a hA s₁ hf₀ hs₁)

variable {K : GroupScheme (Spec (CommRingCat.of k))} (k' : K ⟶ G) [Mono k'.hom.hom]
  {Q : CommGroupScheme (Spec (CommRingCat.of k))} (w : T₀.toGrp ⟶ Q.toGrp)

omit [Mono k'.hom.hom] in
/-- A homomorphism out of `T₀` whose kernel is `T₀ ∩ K`, with `Z_L ≤ K`, is trivial on the
kernel of `T₀ × Z ⟶ T_H` after projecting to `T₀`. -/
theorem kernel_torusImageπ_comp
    (hwker : SubgroupFunctor.range (kernelι w) = (SubgroupFunctor.range k').comap t₀)
    (hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range k') :
    kernelι (X.torusImageπ t₀ hT₀) ≫ fst T₀.toGrp X.Z.toGrp ≫ w = 0 := by
  apply Grp.hom_ext
  change (kernelι (X.torusImageπ t₀ hT₀)).hom.hom ≫ fst T₀.toGrp.X X.Z.X ≫ w.hom.hom = 1
  have h0 : (kernelι (X.torusImageπ t₀ hT₀)).hom.hom ≫ (X.torusImageπ t₀ hT₀).hom.hom = 1 :=
    (mem_range_kernelι_iff _ _).mp (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)
  have hπι : (X.torusImageπ t₀ hT₀).hom.hom ≫ (X.torusImageι t₀ hT₀).hom.hom =
      (X.prodMap t₀).hom.hom ≫ X.q.hom.hom :=
    congrArg (fun f => f.hom.hom) (X.torusImageπ_ι t₀ hT₀)
  have h1 : ((kernelι (X.torusImageπ t₀ hT₀)).hom.hom ≫ (X.prodMap t₀).hom.hom) ≫
      X.q.hom.hom = 1 := by
    rw [Category.assoc, ← hπι, ← Category.assoc, h0, MonObj.one_comp]
  obtain ⟨κ, hκ⟩ := (X.comp_q_eq_one_iff _).mp h1
  have h2 : ((kernelι (X.torusImageπ t₀ hT₀)).hom.hom ≫ fst T₀.toGrp.X X.Z.X) ≫ t₀.hom.hom =
      κ ≫ X.zl.hom.hom := by
    have := congrArg (· ≫ fst G.X X.Z.X) hκ
    simp only [Category.assoc, lift_hom_fst, prodMap_hom_fst] at this
    rw [Category.assoc]
    exact this.symm
  have h3 : (kernelι (X.torusImageπ t₀ hT₀)).hom.hom ≫ fst T₀.toGrp.X X.Z.X ∈
      (SubgroupFunctor.range (kernelι w)).carrier _ := by
    rw [hwker, SubgroupFunctor.mem_comap, h2]
    exact hz _ (SubgroupFunctor.mem_range.mpr ⟨κ, rfl⟩)
  rw [mem_range_kernelι_iff] at h3
  rw [← Category.assoc]
  exact h3

variable (hk : kernelι (X.torusImageπ t₀ hT₀) ≫ fst T₀.toGrp X.Z.toGrp ≫ w = 0)

/-- The homomorphism `T_H ⟶ Q` descended from `T₀ × Z ⟶ T₀ ⟶ Q`. -/
def torusV : (X.torusImage t₀ hT₀).toGrp ⟶ Q.toGrp :=
  FpqcHomDescent.hom (X.torusImageπ t₀ hT₀) (fst T₀.toGrp X.Z.toGrp ≫ w) hk

theorem torusV_fac :
    X.torusImageπ t₀ hT₀ ≫ X.torusV t₀ hT₀ w hk = fst T₀.toGrp X.Z.toGrp ≫ w :=
  FpqcHomDescent.fac _ _ hk

theorem torusIncl_torusV : X.torusIncl t₀ hT₀ ≫ X.torusV t₀ hT₀ w hk = w := by
  rw [torusIncl, Category.assoc, torusV_fac]
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, fst_hom_hom, ← Category.assoc,
    ZExtensionPushout.prodInl_hom_fst, Category.id_comp]

theorem torusV_surjective [Surjective w.hom.hom.left] :
    Surjective (X.torusV t₀ hT₀ w hk).hom.hom.left := by
  have h := congrArg (fun f => f.hom.hom.left) (X.torusIncl_torusV t₀ hT₀ w hk)
  simp only [Grp.comp_hom_hom, Over.comp_left] at h
  have : Surjective ((X.torusIncl t₀ hT₀).hom.hom.left ≫ (X.torusV t₀ hT₀ w hk).hom.hom.left) := by
    rw [h]
    infer_instance
  exact Surjective.of_comp (X.torusIncl t₀ hT₀).hom.hom.left (X.torusV t₀ hT₀ w hk).hom.hom.left

theorem torusV_flat_lfp (hQ : IsTorus Q.toGrp) [Surjective w.hom.hom.left] :
    Flat (X.torusV t₀ hT₀ w hk).hom.hom.left ∧
      LocallyOfFinitePresentation (X.torusV t₀ hT₀ w hk).hom.hom.left := by
  have hQ' := hQ.isConnectedReductive_of_fieldSplitting
  have := hQ'.smooth
  have := hQ'.isAffineHom
  have := hQ'.connectedSpace
  have : GeometricallyIntegral Q.toGrp.X.hom :=
    smoothConnectedAffineGeometry.1 k _ inferInstance inferInstance inferInstance
  have : IsLocallyNoetherian Q.toGrp.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian Q.toGrp.X.hom
  have : IsReduced Q.toGrp.X.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian Q.toGrp.X.hom
  have hT := (X.torusImage_isTorus t₀ hT₀).isConnectedReductive_of_fieldSplitting
  have := hT.smooth
  have : LocallyOfFiniteType ((X.torusV t₀ hT₀ w hk).hom.hom.left ≫ Q.toGrp.X.hom) := by
    rw [Over.w (X.torusV t₀ hT₀ w hk).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (X.torusV t₀ hT₀ w hk).hom.hom.left :=
    locallyOfFiniteType_of_comp _ Q.toGrp.X.hom
  have := X.torusV_surjective t₀ hT₀ w hk
  have : QuasiCompact (X.torusV t₀ hT₀ w hk).hom.hom.left := HomImage.quasiCompact_hom _
  exact ⟨DominantHomFlat.flat_of_isDominant _, inferInstance⟩

include hf₀ hs₁ in
/-- The kernel of the descended homomorphism is the image of `S₀ × Z`. -/
theorem range_kernel_torusV
    (hwker : SubgroupFunctor.range (kernelι w) = (SubgroupFunctor.range k').comap t₀)
    (ha : SubgroupFunctor.range a ≤ SubgroupFunctor.range k')
    (hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range k')
    (gen : SubgroupFunctor.range k' ≤ (SubgroupFunctor.range (X.subImageι a hA)).comap X.j) :
    SubgroupFunctor.range (kernelι (X.torusV t₀ hT₀ w hk)) =
      SubgroupFunctor.range (X.sImageι t₀ hT₀ hS₀ f₀) := by
  apply SubgroupFunctor.range_eq_of_comap_eq_of_fppf (X.torusImageπ t₀ hT₀)
  rw [X.range_sImageι t₀ hT₀ hS₀ f₀ a hA s₁ hf₀ hs₁]
  have hq := X.comap_q_eq a (X.subImageι a hA) (X.subImageπ a hA) (X.subImageπ_ι a hA) k' ha hz gen
  have hπι : (X.torusImageπ t₀ hT₀).hom.hom ≫ (X.torusImageι t₀ hT₀).hom.hom =
      (X.prodMap t₀).hom.hom ≫ X.q.hom.hom :=
    congrArg (fun f => f.hom.hom) (X.torusImageπ_ι t₀ hT₀)
  have hfv : (X.torusImageπ t₀ hT₀).hom.hom ≫ (X.torusV t₀ hT₀ w hk).hom.hom =
      fst T₀.toGrp.X X.Z.X ≫ w.hom.hom :=
    congrArg (fun f => f.hom.hom) (X.torusV_fac t₀ hT₀ w hk)
  have hL : ∀ (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ (T₀.toGrp ⊗ X.Z.toGrp).X),
      x ∈ ((SubgroupFunctor.range (kernelι (X.torusV t₀ hT₀ w hk))).comap
        (X.torusImageπ t₀ hT₀)).carrier U ↔
      (x ≫ fst T₀.toGrp.X X.Z.X) ≫ t₀.hom.hom ∈ (SubgroupFunctor.range k').carrier U := by
    intro U x
    rw [SubgroupFunctor.mem_comap, mem_range_kernelι_iff, Category.assoc, hfv,
      ← Category.assoc, ← mem_range_kernelι_iff, hwker, SubgroupFunctor.mem_comap]
  have hR : ∀ (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ (T₀.toGrp ⊗ X.Z.toGrp).X),
      x ∈ (((SubgroupFunctor.range (X.subImageι a hA)).comap (X.torusImageι t₀ hT₀)).comap
        (X.torusImageπ t₀ hT₀)).carrier U ↔
      (x ≫ fst T₀.toGrp.X X.Z.X) ≫ t₀.hom.hom ∈ (SubgroupFunctor.range k').carrier U := by
    intro U x
    rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, Category.assoc, hπι,
      ← Category.assoc]
    change x ≫ (X.prodMap t₀).hom.hom ∈
      ((SubgroupFunctor.range (X.subImageι a hA)).comap X.q).carrier U ↔ _
    rw [hq, SubgroupFunctor.mem_comap, Category.assoc, fst_hom_hom, X.prodMap_hom_fst t₀]
    simp only [Category.assoc]
  apply le_antisymm
  · intro U x hx
    exact (hR U x).mpr ((hL U x).mp hx)
  · intro U x hx
    exact (hL U x).mpr ((hR U x).mp hx)

end SPart

section ToralCentralizer

variable {I : GroupScheme (Spec (CommRingCat.of k))}

/-- If a subgroup `T` is the centralizer of the toral centralizer of `y`, then the points of
`T` lying in `I` are exactly the points of `T` in the toral centralizer. -/
theorem comap_toralCentralizer_eq {A : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : I ⟶ G) (y : A.toGrp ⟶ I) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (t : T.toGrp ⟶ G) (ht : SubgroupFunctor.range t = (toralCentralizer i y).centralizer) :
    (toralCentralizer i y).comap t = (SubgroupFunctor.range i).comap t := by
  apply le_antisymm
  · intro U x hx
    exact hx.1
  · intro U x hx
    refine ⟨hx, ?_⟩
    have hc : x ≫ t.hom.hom ∈ (toralCentralizer i y).centralizer.carrier U := by
      rw [← ht]
      exact SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
    intro V b z hz
    exact hc V b z (range_comp_le_toralCentralizer i y V hz)

end ToralCentralizer

end CentralTorusQuotient

end CentralEnlargement

section ResolutionTorus

variable {k : Type u} [Field k] {I G : GroupScheme (Spec (CommRingCat.of k))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom]

/-- The maximal torus of a torus resolution contains a maximal torus of `I°`: extend the image
of the maximal torus of the simply connected cover to a maximal torus of `I°`; it lies in the
toral centralizer, hence in `T`. -/
theorem exists_maximalTorus_identityComponent_le {i : I ⟶ G} (R : TorusResolution i) :
    ∃ (S₀ : CommGroupScheme (Spec (CommRingCat.of k)))
      (s₁ : S₀.toGrp ⟶ identityComponent I) (f₀ : S₀.toGrp ⟶ R.T.toGrp),
      IsMaximalTorus s₁ ∧ f₀ ≫ R.t = s₁ ≫ identityComponentι I ≫ i := by
  have : Mono i.hom.hom := R.closed.mono_overHom
  have hSsc : IsTorus R.Ssc.toGrp := R.maxSsc.1
  have := hSsc.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : QuasiCompact (R.s ≫ R.πI ≫ R.dI).hom.hom.left := HomImage.quasiCompact_hom _
  have hS' : IsTorus (SchematicImage.image (R.s ≫ R.πI ≫ R.dI)) :=
    IsTorus.isTorus_schematicImage hSsc (R.s ≫ R.πI ≫ R.dI)
  let S' : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { toGrp := SchematicImage.image (R.s ≫ R.πI ≫ R.dI)
      comm := hS'.isCommMonObj }
  obtain ⟨S₀, s₁, hs₁, f', hf'⟩ := exists_maximalTorus_extension_of_finiteType
    (identityComponent I) (T := S') (SchematicImage.inclusion (R.s ≫ R.πI ≫ R.dI)) hS'
    (HomImage.isClosedSubgroup_inclusion (R.s ≫ R.πI ≫ R.dI))
  have hpe : R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I ≫ i =
      (SchematicImage.projection (R.s ≫ R.πI ≫ R.dI) ≫ f') ≫ s₁ ≫ identityComponentι I ≫ i := by
    rw [Category.assoc, reassoc_of% hf', reassoc_of% (SchematicImage.projection_inclusion
      (R.s ≫ R.πI ≫ R.dI))]
  have hle : SubgroupFunctor.range (s₁ ≫ identityComponentι I ≫ i) ≤
      toralCentralizer i (R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I) := by
    intro U x hx
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine ⟨SubgroupFunctor.mem_range.mpr ⟨u ≫ (s₁ ≫ identityComponentι I).hom.hom, ?_⟩, ?_⟩
    · simp only [Grp.comp_hom_hom, Category.assoc]
    · intro V b z hz
      obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hz
      have hw : w ≫ (R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I ≫ i).hom.hom =
          (w ≫ (SchematicImage.projection (R.s ≫ R.πI ≫ R.dI) ≫ f').hom.hom) ≫
            (s₁ ≫ identityComponentι I ≫ i).hom.hom := by
        rw [hpe, Grp.comp_hom_hom _ (s₁ ≫ identityComponentι I ≫ i), Category.assoc]
      have hw' : w ≫ ((R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I) ≫ i).hom.hom =
          w ≫ (R.s ≫ R.πI ≫ R.dI ≫ identityComponentι I ≫ i).hom.hom := by
        simp only [Category.assoc]
      rw [hw', hw, ← Category.assoc]
      rw [commute_iff_eq, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  have : Mono (s₁ ≫ identityComponentι I ≫ i).hom.hom := by
    have : Mono s₁.hom.hom := hs₁.2.1.mono_overHom
    have : Mono (identityComponentι I).hom.hom :=
      (IdentityComponent.isClosedSubgroup_identityComponentι I).mono_overHom
    simp only [Grp.comp_hom_hom]
    infer_instance
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  obtain ⟨f₀, hf₀⟩ := SubgroupFunctor.exists_factor_of_range_le (hle.trans R.contains)
  exact ⟨S₀, s₁, f₀, hs₁, hf₀⟩

end ResolutionTorus

section Assembly

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}

/-- Labesse IV.2: the central torus enlargement `(G × Z)/Z_L` carries the enlarged stable
centralizer, maximal torus and intersection torus compatible with a torus resolution, given
that `I°` is reductive, that `I` is the smallest closed subgroup containing `I°` and the
twisted centre. -/
theorem enlargement_nonempty (M : StableModel L q) (R : TorusResolution M.i)
    (hI : IsConnectedReductive (identityComponent M.I))
    (hZL : twistedCenter L.twist ≤ SubgroupFunctor.range M.i)
    (hgen : ∀ (K' : GroupScheme (Spec (CommRingCat.of F))) (c : K' ⟶ L.group),
      IsClosedSubgroup c →
      SubgroupFunctor.range (identityComponentι M.I ≫ M.i) ≤ SubgroupFunctor.range c →
      twistedCenter L.twist ≤ SubgroupFunctor.range c →
      SubgroupFunctor.range M.i ≤ SubgroupFunctor.range c) :
    Nonempty (Enlargement M R) := by
  obtain ⟨S₀, s₁, f₀, hs₁, hf₀⟩ := exists_maximalTorus_identityComponent_le R
  have hG : IsConnectedReductive L.group := L.quasiSplit.isConnectedReductive
  obtain ⟨X⟩ := CentralTorusQuotient.nonempty hG L.twist
  have : Mono M.i.hom.hom := M.closed.mono_overHom
  have : Mono (identityComponentι M.I).hom.hom :=
    (IdentityComponent.isClosedSubgroup_identityComponentι M.I).mono_overHom
  have : Mono (identityComponentι M.I ≫ M.i).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  have hz : SubgroupFunctor.range X.zl ≤ SubgroupFunctor.range M.i := by
    rw [X.rangeι]
    exact hZL
  have ha : SubgroupFunctor.range (identityComponentι M.I ≫ M.i) ≤ SubgroupFunctor.range M.i := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (identityComponentι M.I).hom.hom, by
      rw [Category.assoc]
      rfl⟩
  have gen : SubgroupFunctor.range M.i ≤
      (SubgroupFunctor.range (X.subImageι (identityComponentι M.I ≫ M.i) hI)).comap X.j := by
    have hc := SubgroupPreimage.isClosedSubgroup X.j
      (X.subImageι (identityComponentι M.I ≫ M.i) hI)
      (X.subImageι_closed (identityComponentι M.I ≫ M.i) hI)
    rw [← SubgroupPreimage.range_inclusion]
    refine hgen _ _ hc ?_ ?_
    · rw [SubgroupPreimage.range_inclusion]
      exact X.range_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι M.I ≫ M.i) hI)
    · rw [SubgroupPreimage.range_inclusion]
      exact X.twistedCenter_le_comap_j _ _ _ (X.subImageπ_ι (identityComponentι M.I ≫ M.i) hI)
  have hwker : SubgroupFunctor.range (kernelι R.v) = (SubgroupFunctor.range M.i).comap R.t :=
    R.quotient.2.2.2.trans (CentralTorusQuotient.comap_toralCentralizer_eq M.i _ R.t R.centralizes)
  have hk := X.kernel_torusImageπ_comp R.t R.maxT.1 M.i R.v hwker hz
  have : Surjective R.v.hom.hom.left := R.quotient.2.1
  have hfl := X.torusV_flat_lfp R.t R.maxT.1 R.v hk R.torusV
  exact ⟨{
    H := X.H
    reductive := X.reductive
    Z := X.Z
    torus := X.torus
    j := X.j
    z := X.z
    closedJ := X.closedJ
    closedZ := X.closedZ
    central := X.central
    overlap := X.overlap
    flat := inferInstance
    surjective := inferInstance
    presentation := inferInstance
    twist := X.twist
    onGroup := X.onGroup
    onCenter := X.onCenter
    I := X.subImage (identityComponentι M.I ≫ M.i) hI
    connected := X.subImage_reductive (identityComponentι M.I ≫ M.i) hI
    i := X.subImageι (identityComponentι M.I ≫ M.i) hI
    closedI := X.subImageι_closed (identityComponentι M.I ≫ M.i) hI
    contains := X.range_z_le _ _ _ (X.subImageπ_ι (identityComponentι M.I ≫ M.i) hI)
    restrict := X.comap_j_eq _ _ _ (X.subImageπ_ι (identityComponentι M.I ≫ M.i) hI) M.i ha hz gen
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
      X.range_kernel_torusV R.t R.maxT.1 hs₁.1 f₀ _ hI s₁ hf₀ hs₁ M.i R.v hk hwker ha hz gen⟩
    v_spec := X.torusIncl_torusV R.t R.maxT.1 R.v hk }⟩

end Assembly

end Langlands.Stabilization.TwistedElliptic
