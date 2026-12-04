import Langlands.Topology.LocalHomeomorphOpens

/-! # The product of a local homeomorphism with an open of its base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace TopCat.LocalHomeomorphOver

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{u}} (Y : X.LocalHomeomorphOver) (O : Opens X)

/-- The restriction of a local-homeomorphism object to a prescribed open in the base. -/
def openPreimage : X.LocalHomeomorphOver :=
  let i : TopCat.of (Y.hom ⁻¹' (O : Set X)) ⟶ Y.left :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  MorphismProperty.Over.mk ⊤ (i ≫ Y.hom)
    (Y.prop.comp (O.isOpen.preimage Y.hom.hom.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph)

private def openPreimageFst : openPreimage Y O ⟶ Y :=
  MorphismProperty.Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl

private def openPreimageSnd : openPreimage Y O ⟶ (opensInclusion X).obj O :=
  MorphismProperty.Over.homMk
    (TopCat.ofHom ⟨fun x => ⟨Y.hom x.1, x.2⟩,
      (Y.hom.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

private def openPreimageFan : BinaryFan Y ((opensInclusion X).obj O) :=
  BinaryFan.mk (openPreimageFst Y O) (openPreimageSnd Y O)

private def openPreimageLift {T : X.LocalHomeomorphOver} (f : T ⟶ Y)
    (g : T ⟶ (opensInclusion X).obj O) : T ⟶ openPreimage Y O := by
  have hw (x : T.left) : Y.hom (f.left x) = (show O from g.left x).val :=
    (ConcreteCategory.congr_hom (MorphismProperty.Over.w f) x).trans
      (ConcreteCategory.congr_hom (MorphismProperty.Over.w g) x).symm
  have hmem (x : T.left) : f.left x ∈ Y.hom ⁻¹' (O : Set X) := by
    change Y.hom (f.left x) ∈ (O : Set X)
    rw [hw x]
    exact (show O from g.left x).property
  exact MorphismProperty.Over.homMk
    (TopCat.ofHom ⟨fun x => ⟨f.left x, hmem x⟩, f.left.hom.continuous.subtype_mk hmem⟩)
    (by
      ext x
      change Y.hom (f.left x) = T.hom x
      exact ConcreteCategory.congr_hom (MorphismProperty.Over.w f) x)

private def openPreimageIsLimit : IsLimit (openPreimageFan Y O) :=
  BinaryFan.IsLimit.mk _ (fun f g => openPreimageLift Y O f g)
    (by intro T f g; apply MorphismProperty.Over.Hom.ext; ext x; rfl)
    (by
      intro T f g
      apply MorphismProperty.Over.Hom.ext
      ext x
      apply Subtype.ext
      change Y.hom (f.left x) = (show O from g.left x).val
      exact (ConcreteCategory.congr_hom (MorphismProperty.Over.w f) x).trans
        (ConcreteCategory.congr_hom (MorphismProperty.Over.w g) x).symm)
    (by
      intro T f g a ha _
      apply MorphismProperty.Over.Hom.ext
      ext x
      apply Subtype.ext
      change (show Y.hom ⁻¹' (O : Set X) from a.left x).val = f.left x
      exact ConcreteCategory.congr_hom (congrArg (fun b => b.left) ha) x)

/-- The categorical product with the open is its actual open preimage. -/
def productOpenPreimageIso : Y ⨯ (opensInclusion X).obj O ≅ openPreimage Y O :=
  (limit.isLimit (pair Y ((opensInclusion X).obj O))).conePointUniqueUpToIso
    (openPreimageIsLimit Y O)

/-- The homeomorphism on domains of the product with an open. -/
def productOpenPreimageHomeomorph : (Y ⨯ (opensInclusion X).obj O).left ≃ₜ
    (Y.hom ⁻¹' (O : Set X)) :=
  TopCat.homeoOfIso ((MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ X ⋙
    Over.forget X).mapIso (productOpenPreimageIso Y O))

@[simp] theorem productOpenPreimageHomeomorph_val (x : (Y ⨯ (opensInclusion X).obj O).left) :
    (productOpenPreimageHomeomorph Y O x).1 =
      (prod.fst : Y ⨯ (opensInclusion X).obj O ⟶ Y).left x := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit (pair Y ((opensInclusion X).obj O)))
    (openPreimageIsLimit Y O) (⟨WalkingPair.left⟩ : Discrete WalkingPair)
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.left) h) x

/-- The domains of products with a fixed open form a functor. -/
def openProductDomain : X.LocalHomeomorphOver ⥤ TopCat.{u} where
  obj Y := (Y ⨯ (opensInclusion X).obj O).left
  map f := (prod.map f (𝟙 ((opensInclusion X).obj O))).left
  map_id Y := by rw [prod.map_id_id]; rfl
  map_comp f g := by
    change (prod.map (f ≫ g) (𝟙 ((opensInclusion X).obj O))).left =
      (prod.map f (𝟙 ((opensInclusion X).obj O)) ≫ prod.map g (𝟙 ((opensInclusion X).obj O))).left
    rw [prod.map_map, Category.id_comp]

/-- The projections from the product domains onto the given open. -/
def openProductDomainProjection :
    openProductDomain O ⟶ (Functor.const X.LocalHomeomorphOver).obj (TopCat.of O) where
  app Y := (prod.snd : Y ⨯ (opensInclusion X).obj O ⟶ _).left
  naturality {Y Z} f := by
    change (prod.map f (𝟙 ((opensInclusion X).obj O)) ≫
      (prod.snd : Z ⨯ (opensInclusion X).obj O ⟶ _)).left =
        (prod.snd : Y ⨯ (opensInclusion X).obj O ⟶ _).left ≫ 𝟙 (TopCat.of O)
    rw [prod.map_snd, Category.comp_id]
    erw [Category.comp_id]

end TopCat.LocalHomeomorphOver
