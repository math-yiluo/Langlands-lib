import Langlands.Topology.LocalHomeomorphBaseChange
import Mathlib.Topology.Sheaves.Functors

/-! # The restriction along a local homeomorphism is ordinary inverse image -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat.LocalHomeomorphOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T S : TopCat.{u}} (f : S ⟶ T)

private def preimageHomeomorph (U : Opens T) :
    ((Opens.map f).obj U : Type u) ≃ₜ {p : U × S // (p.1 : T) = f p.2} where
  toFun x := ⟨(⟨f x.val, x.property⟩, x.val), rfl⟩
  invFun x := ⟨x.1.2, show f x.1.2 ∈ U from x.2 ▸ x.1.1.property⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (Subtype.ext x.2.symm) rfl)
  continuous_toFun :=
    (((f.hom.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

private def opensPullbackObjIso (U : Opens T) :
    (opensInclusion S).obj ((Opens.map f).obj U) ≅
      (pullbackSiteMap f).obj ((opensInclusion T).obj U) :=
  MorphismProperty.Over.isoMk
    (TopCat.isoOfHomeo (X := TopCat.of ((Opens.map f).obj U))
        (Y := TopCat.of {p : (Opens.toTopCat T).obj U × S // U.inclusion' p.1 = f p.2})
        (preimageHomeomorph f U) ≪≫ (pullbackIsoProdSubtype U.inclusion' f).symm)
    (by
      change (TopCat.isoOfHomeo (preimageHomeomorph f U)).hom ≫
        (pullbackIsoProdSubtype U.inclusion' f).inv ≫ pullback.snd U.inclusion' f =
          ((Opens.map f).obj U).inclusion'
      rw [pullbackIsoProdSubtype_inv_snd]
      rfl)

/-- The pullback of a local homeomorphism which is an open inclusion is the inverse-image open. -/
def opensPullbackIso :
    Opens.map f ⋙ opensInclusion S ≅ opensInclusion T ⋙ pullbackSiteMap f :=
  NatIso.ofComponents (opensPullbackObjIso f) (by
    intro U V a
    have : Mono V.inclusion' := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
    have : Mono ((pullbackSiteMap f).obj ((opensInclusion T).obj V)).hom :=
      inferInstanceAs (Mono (pullback.snd V.inclusion' f))
    apply MorphismProperty.Over.Hom.ext
    exact (cancel_mono ((pullbackSiteMap f).obj ((opensInclusion T).obj V)).hom).1
      ((MorphismProperty.Over.w
          ((Opens.map f ⋙ opensInclusion S).map a ≫ (opensPullbackObjIso f V).hom)).trans
        (MorphismProperty.Over.w
          ((opensPullbackObjIso f U).hom ≫ (opensInclusion T ⋙ pullbackSiteMap f).map a)).symm))

section DirectImage

variable (R : Type u) [CommRing R]

private def pushforwardViaSite : TopCat.Sheaf (ModuleCat.{u} R) S ⥤
    TopCat.Sheaf (ModuleCat.{u} R) T :=
  ((opensSheafEquiv S (ModuleCat.{u} R)).functor ⋙ sitePushforward f R) ⋙
    (opensSheafEquiv T (ModuleCat.{u} R)).inverse

private def pushforwardViaSiteIsoOrdinary :
    pushforwardViaSite f R ≅ TopCat.Sheaf.pushforward (ModuleCat.{u} R) f := by
  let M := ModuleCat.{u} R
  let J := Opens.grothendieckTopology T
  let K := Opens.grothendieckTopology S
  let E := opensSheafEquiv S M
  let I := sheafToPresheaf J M
  let I' := sheafToPresheaf K M
  let P := (Functor.whiskeringLeft (Opens T)ᵒᵖ (Opens S)ᵒᵖ M).obj (Opens.map f).op
  let e : pushforwardViaSite f R ⋙ I ≅ (E.functor ⋙ E.inverse) ⋙ I' ⋙ P :=
    NatIso.ofComponents (fun A => Functor.isoWhiskerRight (NatIso.op (opensPullbackIso f))
      (E.functor.obj A).obj) (by
        intro A B a
        refine NatTrans.ext (funext fun U => ?_)
        exact ((E.functor.map a).hom.naturality _).symm)
  let e' : pushforwardViaSite f R ⋙ I ≅ TopCat.Sheaf.pushforward M f ⋙ I := e ≪≫
    Functor.isoWhiskerRight E.unitIso.symm (I' ⋙ P) ≪≫ Functor.leftUnitor _
  exact NatIso.ofComponents (fun A => (fullyFaithfulSheafToPresheaf J M).preimageIso (e'.app A))
    (fun {_ _} a => I.map_injective (e'.hom.naturality a))

/-- On the site of local homeomorphisms the ordinary direct image is precomposition
along base change. -/
def sitePushforwardIsoOrdinary :
    (opensSheafEquiv S (ModuleCat.{u} R)).functor ⋙ sitePushforward f R ≅
      TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙ (opensSheafEquiv T (ModuleCat.{u} R)).functor := by
  let A := (opensSheafEquiv S (ModuleCat.{u} R)).functor ⋙ sitePushforward f R
  let E := opensSheafEquiv T (ModuleCat.{u} R)
  exact A.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft A E.counitIso.symm ≪≫
    (Functor.associator A E.inverse E.functor).symm ≪≫
    Functor.isoWhiskerRight (pushforwardViaSiteIsoOrdinary f R) E.functor

end DirectImage

variable (hf : IsLocalHomeomorph f) (R : Type u) [CommRing R]

/-- Direct image computed by base change along a local homeomorphism identifies
with ordinary direct image. -/
def pushforwardIsoOrdinary : pushforward f hf R ≅ TopCat.Sheaf.pushforward (ModuleCat.{u} R) f :=
  pushforwardViaSiteIsoOrdinary f R

/-- Restriction on the local-homeomorphism site gives the ordinary inverse image. -/
def restrictionIsoOrdinary :
    restriction f hf R ≅ TopCat.Sheaf.pullback (ModuleCat.{u} R) f :=
  Adjunction.leftAdjointUniq
    (Adjunction.ofNatIsoRight (restrictionPushforwardAdjunction f hf R) (pushforwardIsoOrdinary f hf R))
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f)

end TopCat.LocalHomeomorphOver
