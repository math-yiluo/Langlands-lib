import Langlands.Topology.LocalHomeomorphRestriction

/-! # Base change on local-homeomorphism sites -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat.LocalHomeomorphOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {T S : TopCat.{u}} (f : S ⟶ T)

private instance : PreservesLimitsOfShape WalkingCospan (pullbackSiteMap f) := by
  let G (U : TopCat.{u}) := MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ U
  have : PreservesLimitsOfShape WalkingCospan (pullbackSiteMap f ⋙ G S) :=
    preservesLimitsOfShape_of_natIso
      (MorphismProperty.Over.pullbackCompForgetIso (P := TopCat.isLocalHomeomorph) (Q := ⊤) f).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (pullbackSiteMap f) (G S)

/-- Base change along any continuous map is continuous for the local-homeomorphism sites. -/
instance pullbackSiteMap_continuous : (pullbackSiteMap f).IsContinuous (topology T) (topology S) := by
  change (pullbackSiteMap f).IsContinuous (precoverage T).toGrothendieck (precoverage S).toGrothendieck
  apply Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy
  intro U R hR
  change R ∈ ((Types.jointlySurjectivePrecoverage.comap (points S)).comap (pullbackSiteMap f)) U
  rw [← Precoverage.comap_comp, Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
  intro x
  change ((pullback U.hom f : TopCat.{u}) : Type u) at x
  obtain ⟨V, g, hg, v, hv⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (points T)).mp hR
      (pullback.fst U.hom f x)
  change g.left v = pullback.fst U.hom f x at hv
  have hpair : V.hom v = f (pullback.snd U.hom f x) := calc
    _ = U.hom (g.left v) := (ConcreteCategory.congr_hom (MorphismProperty.Over.w g) v).symm
    _ = U.hom (pullback.fst U.hom f x) := congrArg U.hom hv
    _ = _ := ConcreteCategory.congr_hom (pullback.condition (f := U.hom) (g := f)) x
  let y := (pullbackIsoProdSubtype V.hom f).inv ⟨⟨v, pullback.snd U.hom f x⟩, hpair⟩
  refine ⟨V, g, hg, y, ?_⟩
  let a := ((pullbackSiteMap f).map g).left
  change a y = x
  apply (homeoOfIso (pullbackIsoProdSubtype U.hom f)).injective
  change (pullbackIsoProdSubtype U.hom f).hom (a y) = (pullbackIsoProdSubtype U.hom f).hom x
  rw [pullbackIsoProdSubtype_hom_apply, pullbackIsoProdSubtype_hom_apply]
  apply Subtype.ext
  apply Prod.ext
  · have ha : a ≫ pullback.fst U.hom f = pullback.fst V.hom f ≫ g.left :=
      pullback.lift_fst _ _ _
    exact (ConcreteCategory.congr_hom ha y).trans
      ((congrArg g.left (pullbackIsoProdSubtype_inv_fst_apply _ _ _)).trans hv)
  · have ha : a ≫ pullback.snd U.hom f = pullback.snd V.hom f := pullback.lift_snd _ _ _
    exact (ConcreteCategory.congr_hom ha y).trans (pullbackIsoProdSubtype_inv_snd_apply _ _ _)

/-- Direct image on local homeomorphisms is precomposition along base change. -/
def sitePushforward (R : Type u) [CommRing R] :
    CategoryTheory.Sheaf (topology S) (ModuleCat.{u} R) ⥤
      CategoryTheory.Sheaf (topology T) (ModuleCat.{u} R) :=
  (pullbackSiteMap f).sheafPushforwardContinuous (ModuleCat.{u} R) (topology T) (topology S)

end TopCat.LocalHomeomorphOver
