import Langlands.Topology.LocalHomeomorphPullbackSections

/-! # Sections pulled back along a local homeomorphism on any open -/
noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat.LocalHomeomorphOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T S : TopCat.{u}} (f : S ⟶ T) (hf : IsLocalHomeomorph f) (R : Type u) [CommRing R]

/-- The map from the inverse-image open, postcomposed with `f`, to the original open. -/
def openRestrictionArrow (O : Opens T) :
    (post f hf).obj ((opensInclusion S).obj ((Opens.map f).obj O)) ⟶ (opensInclusion T).obj O :=
  (post f hf).map ((opensPullbackIso f).hom.app O) ≫
    (postPullbackAdjunction f hf).counit.app ((opensInclusion T).obj O)

/-- On points the map of opens is the restriction of the original map. -/
theorem openRestrictionArrow_apply (O : Opens T) (x : (Opens.map f).obj O) :
    ((openRestrictionArrow f hf O).left x).val = f x.val :=
  congrArg (fun k : ((opensInclusion S).obj ((Opens.map f).obj O)).left ⟶ T => k x)
    (MorphismProperty.Over.w (openRestrictionArrow f hf O))

/-- For the equivalence between sheaves on opens and sheaves on local homeomorphisms,
the inverse counit followed by the inverse unit along an arrow from an open is the
restriction map of the original sheaf. -/
private theorem counitInv_comp_unitInv
    (H : CategoryTheory.Sheaf (topology S) (ModuleCat.{u} R))
    {W : S.LocalHomeomorphOver} {W' : Opens S} (k : (opensInclusion S).obj W' ⟶ W) :
    ((opensSheafEquiv S (ModuleCat.{u} R)).counitIso.inv.app H).hom.app (op W) ≫
      ((opensSheafEquiv S (ModuleCat.{u} R)).functor.obj
        ((opensSheafEquiv S (ModuleCat.{u} R)).inverse.obj H)).obj.map k.op ≫
      ((opensSheafEquiv S (ModuleCat.{u} R)).unitIso.inv.app
        ((opensSheafEquiv S (ModuleCat.{u} R)).inverse.obj H)).hom.app (op W') =
    H.obj.map k.op := by
  let E := opensSheafEquiv S (ModuleCat.{u} R)
  have h1 : (E.unitIso.inv.app (E.inverse.obj H)).hom.app (op W') =
      (E.counitIso.hom.app H).hom.app (op ((opensInclusion S).obj W')) :=
    congr_app (congrArg InducedCategory.Hom.hom (E.unitInv_app_inverse H)) (op W')
  have h2 : (E.functor.obj (E.inverse.obj H)).obj.map k.op ≫
      (E.counitIso.hom.app H).hom.app (op ((opensInclusion S).obj W')) =
      (E.counitIso.hom.app H).hom.app (op W) ≫ H.obj.map k.op :=
    (E.counitIso.hom.app H).hom.naturality k.op
  have h3 : (E.counitIso.inv.app H).hom.app (op W) ≫ (E.counitIso.hom.app H).hom.app (op W) =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
    rfl
  change (E.counitIso.inv.app H).hom.app (op W) ≫
      (E.functor.obj (E.inverse.obj H)).obj.map k.op ≫
        (E.unitIso.inv.app (E.inverse.obj H)).hom.app (op W') = H.obj.map k.op
  rw [h1, h2, ← Category.assoc, h3, Category.id_comp]

/-- The unit of the adjunction between restriction along `f` and ordinary direct image,
evaluated at an open: identify the section with a section on the site of local
homeomorphisms and restrict it along `openRestrictionArrow`. -/
theorem ofNatIsoRight_unit_app_open (F : TopCat.Sheaf (ModuleCat.{u} R) T) (O : Opens T) :
    ((Adjunction.ofNatIsoRight (restrictionPushforwardAdjunction f hf R)
        (pushforwardIsoOrdinary f hf R)).unit.app F).hom.app (op O) =
      ((opensSheafEquiv T (ModuleCat.{u} R)).unitIso.hom.app F).hom.app (op O) ≫
        ((opensSheafEquiv T (ModuleCat.{u} R)).functor.obj F).obj.map
          (openRestrictionArrow f hf O).op := by
  let adj := restrictionPushforwardAdjunction f hf R
  let iso := pushforwardIsoOrdinary f hf R
  let ET := opensSheafEquiv T (ModuleCat.{u} R)
  let ES := opensSheafEquiv S (ModuleCat.{u} R)
  let Z := ET.functor.obj F
  let H := (siteRestriction f hf R).obj Z
  let ppa := postPullbackAdjunction f hf
  let k := (opensPullbackIso f).hom.app O
  have hu : (Adjunction.ofNatIsoRight adj iso).unit.app F =
      adj.unit.app F ≫ iso.hom.app ((restriction f hf R).obj F) := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.homEquiv_id]
  have hA : (adj.unit.app F).hom.app (op O) =
      (ET.unitIso.hom.app F).hom.app (op O) ≫
        Z.obj.map (ppa.counit.app ((opensInclusion T).obj O)).op ≫
          (ES.counitIso.inv.app H).hom.app (op ((pullbackSiteMap f).obj ((opensInclusion T).obj O))) := by
    simp only [adj, restrictionPushforwardAdjunction, Adjunction.comp_unit_app,
      TopCat.Sheaf.comp_app, Equivalence.toAdjunction_unit]
    simp
    rfl
  have hB : (iso.hom.app ((restriction f hf R).obj F)).hom.app (op O) =
      (ES.functor.obj (ES.inverse.obj H)).obj.map k.op ≫
        (ES.unitIso.inv.app (ES.inverse.obj H)).hom.app (op ((Opens.map f).obj O)) := by
    change 𝟙 _ ≫ ((ES.functor.obj (ES.inverse.obj H)).obj.map k.op ≫
        (ES.unitIso.inv.app (ES.inverse.obj H)).hom.app (op ((Opens.map f).obj O))) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hC := counitInv_comp_unitInv R H
    (W := (pullbackSiteMap f).obj ((opensInclusion T).obj O)) (W' := (Opens.map f).obj O) k
  rw [hu, TopCat.Sheaf.comp_app, hA, hB]
  simp only [Category.assoc]
  rw [hC]
  change (ET.unitIso.hom.app F).hom.app (op O) ≫ Z.obj.map (ppa.counit.app _).op ≫
      Z.obj.map ((post f hf).map k).op = _
  rw [← Functor.map_comp, ← op_comp]
  rfl

/-- The ordinary pullback of a section on an open, written through the site of local
homeomorphisms: identify the section with a section over the original open, restrict
along `openRestrictionArrow`, and apply the identification of restriction with
ordinary inverse image. -/
theorem pullbackOpenSection_of_localHomeomorph (F : TopCat.Sheaf (ModuleCat.{u} R) T) (O : Opens T) :
    TopCat.Sheaf.pullbackOpenSection f F O =
      ((opensSheafEquiv T (ModuleCat.{u} R)).unitIso.hom.app F).hom.app (op O) ≫
        ((opensSheafEquiv T (ModuleCat.{u} R)).functor.obj F).obj.map
          (openRestrictionArrow f hf O).op ≫
        ((restrictionIsoOrdinary f hf R).hom.app F).hom.app (op ((Opens.map f).obj O)) := by
  let adj₁ := Adjunction.ofNatIsoRight (restrictionPushforwardAdjunction f hf R)
    (pushforwardIsoOrdinary f hf R)
  let adj₂ := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f
  have h := congr_app (congrArg (fun a => a.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F)) (op O)
  change (adj₁.unit.app F).hom.app (op O) ≫
    ((restrictionIsoOrdinary f hf R).hom.app F).hom.app (op ((Opens.map f).obj O)) =
      (adj₂.unit.app F).hom.app (op O) at h
  rw [TopCat.Sheaf.pullbackOpenSection_eq_unit, ← h, ofNatIsoRight_unit_app_open f hf R F O,
    Category.assoc]

end TopCat.LocalHomeomorphOver
