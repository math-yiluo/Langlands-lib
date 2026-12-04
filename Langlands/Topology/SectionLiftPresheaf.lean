import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.EtaleSpace

/-! # Germs of lifts of a prescribed section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T : TopCat.{u}} {R : Type u} [CommRing R]
  {A B : T.Presheaf (ModuleCat.{u} R)} (f : A ⟶ B) (s : B.obj (op (⊤ : Opens T)))

private def restrictionOfGlobal (U : Opens T) : B.obj (op U) :=
  B.map (homOfLE (le_top : U ≤ ⊤)).op s

private theorem map_restrictionOfGlobal {U V : (Opens T)ᵒᵖ} (g : U ⟶ V) :
    B.map g (restrictionOfGlobal s U.unop) = restrictionOfGlobal s V.unop := by
  unfold restrictionOfGlobal
  rw [← ModuleCat.comp_apply, ← Functor.map_comp]
  have he : (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ g =
      (homOfLE (le_top : V.unop ≤ ⊤)).op := Subsingleton.elim _ _
  rw [he]

/-- On each open, take the lifts of the restriction of one fixed global section. -/
def sectionLiftPresheaf : T.Presheaf (Type u) where
  obj U := {a : A.obj U // f.app U a = restrictionOfGlobal s U.unop}
  map {U V} g := TypeCat.ofHom fun a => ⟨A.map g a.val, by
    rw [← ModuleCat.comp_apply, f.naturality, ModuleCat.comp_apply, a.property]
    exact map_restrictionOfGlobal s g⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (by
    change A.map (𝟙 U) a.val = a.val
    rw [CategoryTheory.Functor.map_id, ModuleCat.id_apply])
  map_comp g h := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (by
    change A.map (g ≫ h) a.val = A.map h (A.map g a.val)
    rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply])

private def forgetSectionLift : sectionLiftPresheaf f s ⟶ A ⋙ forget (ModuleCat.{u} R) where
  app _ := TypeCat.ofHom fun a => a.val
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

private def stalkForgetIso (A : T.Presheaf (ModuleCat.{u} R)) (x : T) :
    stalk (A ⋙ forget (ModuleCat.{u} R)) x ≅ (forget (ModuleCat.{u} R)).obj (A.stalk x) :=
  (preservesColimitIso (forget (ModuleCat.{u} R)) ((OpenNhds.inclusion x).op ⋙ A)).symm

private theorem stalkForgetIso_hom_germ (A : T.Presheaf (ModuleCat.{u} R))
    (U : Opens T) (x : T) (hx : x ∈ U) (a : A.obj (op U)) :
    (stalkForgetIso A x).hom (germ (A ⋙ forget (ModuleCat.{u} R)) U x hx a) =
      A.germ U x hx a :=
  ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv (forget (ModuleCat.{u} R)) ((OpenNhds.inclusion x).op ⋙ A)
      (op ⟨U, hx⟩)) a

private def sectionLiftStalkMap (x : T) : (sectionLiftPresheaf f s).stalk x → A.stalk x :=
  (stalkForgetIso A x).hom
    ∘ (stalkFunctor (Type u) x).map (forgetSectionLift f s)

/-- The stalk of the lift presheaf maps into the fiber over the prescribed germ. -/
private theorem sectionLiftStalkMap_eq (x : T) (a : (sectionLiftPresheaf f s).stalk x) :
    (stalkFunctor (ModuleCat.{u} R) x).map f (sectionLiftStalkMap f s x a) =
      B.germ ⊤ x _root_.trivial s := by
  obtain ⟨U, hx, a, rfl⟩ := (sectionLiftPresheaf f s).exists_germ_eq a
  dsimp only [sectionLiftStalkMap, Function.comp_apply]
  rw [stalkFunctor_map_germ_apply, stalkForgetIso_hom_germ,
    stalkFunctor_map_germ_apply]
  change B.germ U x hx (f.app (op U) a.val) = _
  rw [a.property, restrictionOfGlobal, B.germ_res_apply]

/-- Two germs of lifts with the same underlying germ agree after an open refinement. -/
private theorem sectionLiftStalkMap_injective (x : T) :
    Function.Injective (sectionLiftStalkMap f s x) := by
  intro a b hab
  have him := (stalkFunctor_map_injective_of_app_injective
    (f := forgetSectionLift f s) (fun _ _ _ h => Subtype.ext h) x)
  have he := ((ConcreteCategory.isIso_iff_bijective (stalkForgetIso A x).hom).mp
    inferInstance).1
  exact him (he hab)

/-- A germ above the prescribed germ is represented by a lift over some open. -/
private theorem exists_preimage_sectionLiftStalkMap (x : T) (a : A.stalk x)
    (ha : (stalkFunctor (ModuleCat.{u} R) x).map f a = B.germ ⊤ x _root_.trivial s) :
    ∃ b, sectionLiftStalkMap f s x b = a := by
  obtain ⟨U, hx, a, rfl⟩ := A.exists_germ_eq a
  rw [stalkFunctor_map_germ_apply] at ha
  obtain ⟨W, hxW, i, j, h⟩ := B.germ_eq x hx (show x ∈ (⊤ : Opens T) from _root_.trivial) _ _ ha
  have hj : j = homOfLE (le_top : W ≤ ⊤) := Subsingleton.elim _ _
  let b : (sectionLiftPresheaf f s).obj (op W) := ⟨A.map i.op a, by
    rw [← ModuleCat.comp_apply, f.naturality, ModuleCat.comp_apply, h, hj]
    rfl⟩
  refine ⟨(sectionLiftPresheaf f s).germ W x hxW b, ?_⟩
  dsimp only [sectionLiftStalkMap, Function.comp_apply]
  rw [stalkFunctor_map_germ_apply, stalkForgetIso_hom_germ]
  exact A.germ_res_apply i x hxW a

/-- A germ of local lifts is the same as a lift of the prescribed germ. -/
def sectionLiftFiberEquiv (x : T) :
    (sectionLiftPresheaf f s).stalk x ≃
      {a : A.stalk x // (stalkFunctor (ModuleCat.{u} R) x).map f a = B.Γgerm x s} :=
  Equiv.ofBijective (fun a => ⟨sectionLiftStalkMap f s x a, sectionLiftStalkMap_eq f s x a⟩)
    ⟨fun _ _ h => sectionLiftStalkMap_injective f s x (congrArg Subtype.val h),
      fun a => by
        obtain ⟨b, hb⟩ := exists_preimage_sectionLiftStalkMap f s x a.val a.property
        exact ⟨b, Subtype.ext hb⟩⟩

/-- The germ of a local lift corresponds to the germ of its underlying section. -/
@[simp]
theorem sectionLiftFiberEquiv_germ (U : Opens T) (x : T) (hx : x ∈ U)
    (a : (sectionLiftPresheaf f s).obj (op U)) :
    (sectionLiftFiberEquiv f s x ((sectionLiftPresheaf f s).germ U x hx a)).val =
      A.germ U x hx a.val := by
  change sectionLiftStalkMap f s x ((sectionLiftPresheaf f s).germ U x hx a) =
    A.germ U x hx a.val
  dsimp only [sectionLiftStalkMap, Function.comp_apply]
  rw [stalkFunctor_map_germ_apply, stalkForgetIso_hom_germ]
  rfl

end TopCat.Presheaf
