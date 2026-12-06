import Langlands.Topology.ConstantModuleSheaf
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Limits of constant module sheaves on locally connected spaces -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X : TopCat.{u}) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{u} R
set_option hygiene false in
local notation "J" => Opens.grothendieckTopology X

/-- The sheaf of locally constant functions, functorial in the module. -/
def locallyConstantModuleSheafFunctor : M ⥤ X.Sheaf M where
  obj := locallyConstantModuleSheaf X R
  map f := ⟨{
    app U := ModuleCat.ofHom (LocallyConstant.mapₗ R f.hom)
    naturality := by intros; ext; rfl }⟩
  map_id _ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext
    rfl
  map_comp _ _ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext
    rfl

private def constToLocallyConstantNatTrans :
    Functor.const (Opens X)ᵒᵖ ⟶ locallyConstantModuleSheafFunctor X R ⋙ sheafToPresheaf (J) (M) where
  app N :=
    { app U := ModuleCat.ofHom (LocallyConstant.constₗ R)
      naturality := by intros; ext; rfl }
  naturality := by intros; ext; rfl

/-- The constant sheaf identification with locally constant functions is
natural in the coefficient module. -/
def constantModuleSheafFunctorIso :
    constantSheaf (J) (M) ≅ locallyConstantModuleSheafFunctor X R := by
  let F := Functor.const (Opens X)ᵒᵖ (C := M)
  let L := locallyConstantModuleSheafFunctor X R
  let I := sheafToPresheaf (J) (M)
  let a := sheafificationAdjunction (J) (M)
  let S := presheafToSheaf (J) (M)
  let η : F ⟶ L ⋙ I := constToLocallyConstantNatTrans X R
  refine NatIso.ofComponents (constantModuleSheafIso X R) ?_
  intro N N' f
  change S.map (F.map f) ≫ S.map (η.app N') ≫ a.counit.app (L.obj N') =
    (S.map (η.app N) ≫ a.counit.app (L.obj N)) ≫ L.map f
  rw [← S.map_comp_assoc, η.naturality, S.map_comp, Category.assoc, Category.assoc]
  exact congrArg (S.map (η.app N) ≫ ·) (a.counit.naturality (L.map f))

section Components

variable [LocallyConnectedSpace X]

private def locallyConstantComponentsEquiv (U : Opens X) (N : M) :
    LocallyConstant U N ≃ (ConnectedComponents U → N) := by
  letI : LocallyConnectedSpace U := U.isOpen.locallyConnectedSpace
  refine
    { toFun := fun f => Quotient.lift f fun a b hab => by
        have he : connectedComponent a = connectedComponent b := hab
        exact f.apply_eq_of_isPreconnected isPreconnected_connectedComponent
          mem_connectedComponent (connectedComponent_eq_iff_mem.mp he.symm)
      invFun := fun g => ⟨g ∘ ConnectedComponents.mk,
        IsLocallyConstant.of_constant_on_connected_components (fun a b hb =>
          congrArg g (ConnectedComponents.coe_eq_coe'.mpr hb))⟩
      left_inv := fun f => LocallyConstant.ext (fun _ => rfl)
      right_inv := fun g => funext (fun z => Quotient.inductionOn z fun _ => rfl) }

set_option hygiene false in
local notation "L" => locallyConstantModuleSheafFunctor X R

private def locallyConstantEvaluationIso (U : (Opens X)ᵒᵖ) :
    (L ⋙ sheafToPresheaf (J) (M) ⋙ (evaluation (Opens X)ᵒᵖ (M)).obj U) ⋙ forget (M) ≅
      forget (M) ⋙ coyoneda.obj (op (ConnectedComponents U.unop)) := by
  refine NatIso.ofComponents (fun N =>
    ((locallyConstantComponentsEquiv X R U.unop N).trans TypeCat.homEquiv.symm).toIso) ?_
  intro N N' f
  apply ConcreteCategory.hom_ext
  intro s
  apply ConcreteCategory.hom_ext
  intro z
  exact Quotient.inductionOn z fun _ => rfl

/-- On a locally connected space, the constant module sheaf functor
preserves limits of diagrams of modules. -/
instance constantModuleSheaf_preservesLimitsOfShape {I : Type u} [Category.{u} I] :
    PreservesLimitsOfShape I (constantSheaf (J) (M)) := by
  have : ReflectsLimits (forget (M)) := reflectsLimits_of_reflectsIsomorphisms
  have h (U : (Opens X)ᵒᵖ) : PreservesLimitsOfShape I
      (L ⋙ sheafToPresheaf (J) (M) ⋙ (evaluation (Opens X)ᵒᵖ (M)).obj U) := by
    have : PreservesLimitsOfShape I
        ((L ⋙ sheafToPresheaf (J) (M) ⋙ (evaluation (Opens X)ᵒᵖ (M)).obj U) ⋙ forget (M)) :=
      preservesLimitsOfShape_of_natIso (locallyConstantEvaluationIso X R U).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget (M))
  have : PreservesLimitsOfShape I (L ⋙ sheafToPresheaf (J) (M)) :=
    preservesLimitsOfShape_of_evaluation _ I h
  have : ReflectsLimitsOfShape I (sheafToPresheaf (J) (M)) :=
    inferInstanceAs (ReflectsLimitsOfShape I (ObjectProperty.ι _))
  have : PreservesLimitsOfShape I (L) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf (J) (M))
  exact preservesLimitsOfShape_of_natIso (constantModuleSheafFunctorIso X R).symm

end Components

section ConstantDiagram

variable [LocallyConnectedSpace X] [ConnectedSpace X]

set_option hygiene false in
local notation "adj" => constantSheafAdj (J) (M) (isTerminalTop (α := Opens X))

omit [LocallyConnectedSpace X] in
private theorem constantModuleSheafUnit_isIso (N : M) :
    IsIso ((adj).unit.app N) := by
  let U := op (⊤ : Opens X)
  let E := (sheafSections (J) (M)).obj U
  let C : CategoryTheory.Sheaf (J) (M) := locallyConstantModuleSheaf X R N
  let F := (Functor.const (Opens X)ᵒᵖ).obj N
  let a := sheafificationAdjunction (J) (M)
  let f : F ⟶ (sheafToPresheaf (J) (M)).obj C := (constToLocallyConstantNatTrans X R).app N
  let e := constantModuleSheafIso X R N
  have h : (a.unit.app F) ≫ (sheafToPresheaf (J) (M)).map
      ((presheafToSheaf (J) (M)).map f ≫ a.counit.app C) = f := by
    rw [Functor.map_comp, ← Functor.comp_map, ← Category.assoc, ← a.unit.naturality f,
      Category.assoc, a.right_triangle_components]
    exact Category.comp_id f
  have hu : (adj).unit.app N = (a.unit.app F).app U := by
    rw [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
    exact Category.id_comp _
  have he : (adj).unit.app N ≫ E.map e.hom = f.app U := by
    rw [hu]
    exact congr_app h U
  let d := connectedConstantSectionsIso X R N
  have hd : d.inv = (f.app U) ≫ E.map e.inv := rfl
  have hunit : (adj).unit.app N = d.inv := by
    rw [hd, ← he, Category.assoc, ← E.map_comp, e.hom_inv_id, E.map_id]
    exact (Category.comp_id ((adj).unit.app N)).symm
  rw [hunit]
  infer_instance

/-- A limit of constant sheaves on a connected, locally connected space is
the constant sheaf of the limit of their global section modules. -/
def limitOfConstantModuleSheavesIso {I : Type u} [Category.{u} I]
    (T : I ⥤ CategoryTheory.Sheaf (J) (M))
    (hT : ∀ i, CategoryTheory.Sheaf.IsConstant (J) (T.obj i)) :
    limit T ≅ (constantSheaf (J) (M)).obj
      (limit (T ⋙ (sheafSections (J) (M)).obj (op (⊤ : Opens X)))) := by
  let C := constantSheaf (J) (M)
  let Γ := (sheafSections (J) (M)).obj (op (⊤ : Opens X))
  have (N : M) : IsIso ((adj).unit.app N) := constantModuleSheafUnit_isIso X R N
  have : IsIso (adj).unit := NatIso.isIso_of_isIso_app _
  let fc := (adj).fullyFaithfulLOfIsIsoUnit
  letI : C.Full := fc.full
  letI : C.Faithful := fc.faithful
  let ε := Functor.whiskerLeft T (adj).counit
  have (i : I) : IsIso (ε.app i) :=
    (CategoryTheory.Sheaf.isConstant_iff_isIso_counit_app (J) (T.obj i)
      (isTerminalTop (α := Opens X))).mp (hT i)
  have : IsIso ε := NatIso.isIso_of_isIso_app _
  exact (HasLimit.isoOfNatIso (asIso ε)).symm ≪≫ (preservesLimitIso C (T ⋙ Γ)).symm

end ConstantDiagram

end TopCat
