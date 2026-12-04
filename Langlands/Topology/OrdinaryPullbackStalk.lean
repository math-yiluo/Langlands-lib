import Langlands.Geometry.FormalGroup.DeligneStalkUBaseChange
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Sections and stalks of ordinary pullback -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat.Sheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u} [CommRing R]

private def pullbackPresheafUnit :
    TopCat.Sheaf.forget (ModuleCat.{u} R) Y ⋙ Presheaf.pullback (ModuleCat.{u} R) f ⟶
      TopCat.Sheaf.pullback (ModuleCat.{u} R) f ⋙ TopCat.Sheaf.forget (ModuleCat.{u} R) X :=
  let H := TopCat.Sheaf.forget (ModuleCat.{u} R) Y ⋙ Presheaf.pullback (ModuleCat.{u} R) f
  let S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)
  let I := TopCat.Sheaf.forget (ModuleCat.{u} R) X
  (Functor.rightUnitor H).inv ≫ Functor.whiskerLeft H
    (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} R)).unit ≫
    (Functor.associator H S I).inv ≫ Functor.whiskerRight (pullbackIso (ModuleCat.{u} R) f).inv I

/-- Pull a section back to the inverse-image open using the ordinary inverse image functor. -/
def pullbackOpenSection (F : Y.Sheaf (ModuleCat.{u} R)) (U : Opens Y) :
    F.obj.obj (op U) ⟶ ((pullback (ModuleCat.{u} R) f).obj F).obj.obj (op ((Opens.map f).obj U)) :=
  ((Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F.obj).app (op U) ≫
    ((pullbackPresheafUnit (R := R) f).app F).app (op ((Opens.map f).obj U))

/-- The pullback of a section is evaluation of the unit of ordinary pullback. -/
theorem pullbackOpenSection_eq_unit (F : Y.Sheaf (ModuleCat.{u} R)) (U : Opens Y) :
    pullbackOpenSection f F U =
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F).hom.app (op U) := by
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let adj₁ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) (ModuleCat.{u} R) J K
  let adj₂ := pullbackPushforwardAdjunction (ModuleCat.{u} R) f
  have hw := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F
  have h := congr_app (congrArg (fun a => a.hom) hw) (op U)
  let P := (Presheaf.pullback (ModuleCat.{u} R) f).obj F.obj
  let η := (Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F.obj
  have he : (adj₁.unit.app F).hom = η ≫
      Functor.whiskerLeft (Opens.map f).op (toSheafify K P) := by
    change (sheafToPresheaf J (ModuleCat.{u} R)).map (adj₁.unit.app F) = _
    dsimp only [adj₁, Functor.sheafPullbackConstruction.sheafAdjunctionContinuous]
    rw [Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app]
    simp only [Iso.refl_hom, NatTrans.id_app]
    rfl
  change (adj₁.unit.app F).hom.app (op U) ≫
    ((pullbackIso (ModuleCat.{u} R) f).inv.app F).hom.app (op ((Opens.map f).obj U)) =
      ((pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F).hom.app (op U) at h
  rw [he, NatTrans.comp_app, Category.assoc] at h
  exact h

/-- Germs of pulled-back sections are carried to germs of the original sections. -/
@[reassoc]
theorem pullbackOpenSection_germ (F : Y.Sheaf (ModuleCat.{u} R)) (U : Opens Y) (x : X) (hx : f x ∈ U) :
    pullbackOpenSection f F U ≫ ((pullback (ModuleCat.{u} R) f).obj F).presheaf.germ _ x hx =
      F.presheaf.germ U (f x) hx ≫ (Langlands.DeligneFormalSpace.inverseImageStalkIso f F x).hom := by
  rw [pullbackOpenSection_eq_unit]
  exact (Langlands.DeligneFormalSpace.inverseImageStalkIso_germ f F x U hx).symm

/-- Pulling back sections is natural in the sheaf. -/
@[reassoc]
theorem pullbackOpenSection_naturality {F G : Y.Sheaf (ModuleCat.{u} R)} (a : F ⟶ G) (U : Opens Y) :
    a.hom.app (op U) ≫ pullbackOpenSection f G U =
      pullbackOpenSection f F U ≫ ((pullback (ModuleCat.{u} R) f).map a).hom.app (op ((Opens.map f).obj U)) := by
  let η := (Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit
  let μ := pullbackPresheafUnit (R := R) f
  let i := ((Opens.map f).obj U)
  have he := congr_app (η.naturality a.hom) (op U)
  have hm := congr_app (μ.naturality a) (op i)
  change a.hom.app (op U) ≫ (η.app G.obj).app (op U) =
    (η.app F.obj).app (op U) ≫ ((Presheaf.pullback (ModuleCat.{u} R) f).map a.hom).app (op i) at he
  change ((Presheaf.pullback (ModuleCat.{u} R) f).map a.hom).app (op i) ≫ (μ.app G).app (op i) =
    (μ.app F).app (op i) ≫ ((pullback (ModuleCat.{u} R) f).map a).hom.app (op i) at hm
  simp only [pullbackOpenSection, Category.assoc]
  rw [← Category.assoc, he, Category.assoc, hm]

/-- Pulling back sections commutes with restriction to a smaller open. -/
@[reassoc]
theorem pullbackOpenSection_restrict (F : Y.Sheaf (ModuleCat.{u} R)) {U V : Opens Y} (i : U ⟶ V) :
    F.obj.map i.op ≫ pullbackOpenSection f F U =
      pullbackOpenSection f F V ≫ ((pullback (ModuleCat.{u} R) f).obj F).obj.map ((Opens.map f).map i).op := by
  let η := (Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F.obj
  let μ := (pullbackPresheafUnit (R := R) f).app F
  have he := η.naturality i.op
  have hm := μ.naturality ((Opens.map f).map i).op
  change F.obj.map i.op ≫ η.app (op U) = η.app (op V) ≫
    ((Presheaf.pullback (ModuleCat.{u} R) f).obj F.obj).map ((Opens.map f).map i).op at he
  simp only [pullbackOpenSection, Category.assoc]
  rw [← Category.assoc, he, Category.assoc]
  exact congrArg (fun t => η.app (op V) ≫ t) hm

/-- A family of stalk elements represented by sections in neighborhoods of all
points glues to a global section. -/
theorem exists_globalSection_of_locally_represented_germs (F : X.Sheaf (ModuleCat.{u} R)) (g : ∀ x : X, F.presheaf.stalk x)
    (h : ∀ x : X, ∃ (U : Opens X), x ∈ U ∧ ∃ a : F.obj.obj (op U),
      ∀ y (hy : y ∈ U), F.presheaf.germ U y hy a = g y) :
    ∃ a : F.obj.obj (op (⊤ : Opens X)), ∀ x, F.presheaf.Γgerm x a = g x := by
  choose U hx a ha using h
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  have hc : Presheaf.IsCompatible F.obj U a := by
    intro i j
    apply Presheaf.section_ext F (U i ⊓ U j)
    intro x hx
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply, ha, ha]
  obtain ⟨b, hb, _⟩ := (Presheaf.isSheaf_iff_isSheafUniqueGluing F.obj).mp F.property U a hc
  let i : (⊤ : Opens X) ⟶ iSup U := homOfLE hU.ge
  refine ⟨F.obj.map i.op b, fun x => ?_⟩
  change F.presheaf.germ ⊤ x _root_.trivial (F.obj.map i.op b) = g x
  rw [F.presheaf.germ_res_apply, ← F.presheaf.germ_res_apply (Opens.leSupr U x) x (hx x) b, hb, ha]

end TopCat.Sheaf
