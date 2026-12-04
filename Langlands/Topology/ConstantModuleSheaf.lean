import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Points

/-! # The constant module sheaf on the ordinary topology -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace TopCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (T : TopCat.{u}) (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The locally constant module-valued functions on the opens of a space. -/
def locallyConstantModulePresheaf : T.Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (LocallyConstant U.unop M)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ R ⟨Set.inclusion f.unop.le,
    continuous_subtype_val.subtype_mk _⟩)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def locallyConstantPredicate : LocalPredicate (fun _ : T => M) where
  pred f := IsLocallyConstant f
  res i f hf := hf.comp_continuous (Opens.isOpenEmbedding_of_le i.le).continuous
  locality f hf := by
    let _ : TopologicalSpace M := ⊥
    have _ : DiscreteTopology M := ⟨rfl⟩
    apply (IsLocallyConstant.iff_continuous f).mpr
    apply (continuousLocal T M).locality f
    intro x
    obtain ⟨V, hx, i, hi⟩ := hf x
    exact ⟨V, hx, i, hi.continuous⟩

private def locallyConstantForgetIso :
    locallyConstantModulePresheaf T R M ⋙ forget (ModuleCat.{u} R) ≅
      subpresheafToTypes (locallyConstantPredicate T R M).toPrelocalPredicate :=
  NatIso.ofComponents (fun _ =>
    { hom := TypeCat.ofHom (fun s => ⟨s.toFun, s.isLocallyConstant⟩)
      inv := TypeCat.ofHom (fun s => ⟨s.val, s.property⟩) }) (by intros; rfl)

/-- The sheaf of locally constant module-valued functions. -/
def locallyConstantModuleSheaf : T.Sheaf (ModuleCat.{u} R) := by
  haveI : ReflectsLimits (forget (ModuleCat.{u} R)) := reflectsLimits_of_reflectsIsomorphisms
  exact ⟨locallyConstantModulePresheaf T R M,
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{u} R))
      ((Presheaf.isSheaf_of_iso_iff (locallyConstantForgetIso T R M)).mpr
        (subpresheafToTypes.isSheaf (locallyConstantPredicate T R M)))⟩

private def constToLocallyConstant : (Functor.const (Opens T)ᵒᵖ).obj M ⟶
    locallyConstantModulePresheaf T R M where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ R)
  naturality _ _ _ := by ext; rfl

private instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology T)
    (constToLocallyConstant T R M) where
  equalizerSieve_mem {U} a b hab := by
    apply (Opens.mem_grothendieckTopology _).mpr
    intro x hx
    have h : a = b := congrArg (fun s : LocallyConstant U.unop M => s ⟨x, hx⟩) hab
    subst b
    exact ⟨U.unop, 𝟙 _, rfl, hx⟩

private instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
    (constToLocallyConstant T R M) where
  imageSieve_mem {U} s := by
    apply (Opens.mem_grothendieckTopology _).mpr
    intro x hx
    let s' : LocallyConstant U M := s
    let xU : U := ⟨x, hx⟩
    let W : Set U := {y | s' y = s' xU}
    let V : Opens T := ⟨Subtype.val '' W,
      U.2.isOpenEmbedding_subtypeVal.isOpenMap _ (s'.isLocallyConstant.isOpen_fiber (s' xU))⟩
    let i : V ⟶ U := homOfLE (fun _ ⟨y, _, hy⟩ => hy ▸ y.property)
    refine ⟨V, i, ⟨s' xU, ?_⟩, ⟨xU, rfl, rfl⟩⟩
    apply LocallyConstant.ext
    intro y
    change s' xU = s' (Set.inclusion i.le y)
    obtain ⟨yU, hyU, hy⟩ := y.property
    have hyi : yU = Set.inclusion i.le y := Subtype.ext hy
    rw [← hyi]
    exact hyU.symm

/-- The constant module sheaf is the sheaf of locally constant functions. -/
def constantModuleSheafIso :
    (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M ≅
      locallyConstantModuleSheaf T R M := by
  let J := Opens.grothendieckTopology T
  let f := constToLocallyConstant T R M
  have hw : J.W f := by
    rw [(Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology T).W_iff f]
    rintro ⟨p, _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact p.toPresheafFiber_map_bijective f
  haveI : IsIso ((presheafToSheaf J _).map f) := (J.W_iff f).mp hw
  exact asIso ((presheafToSheaf J _).map f) ≪≫
    asIso ((sheafificationAdjunction J _).counit.app (locallyConstantModuleSheaf T R M))

/-- On a preconnected open, taking the germ of a locally constant section is bijective. -/
theorem bijective_locallyConstantModuleGerm (U : Opens T) [PreconnectedSpace U]
    (x : T) (hx : x ∈ U) :
    Function.Bijective ((locallyConstantModulePresheaf T R M).germ U x hx) := by
  let F := locallyConstantModulePresheaf T R M
  constructor
  · intro s t h
    obtain ⟨W, hxW, i, j, hij⟩ := F.germ_eq x hx hx s t h
    let s' : LocallyConstant U M := s
    let t' : LocallyConstant U M := t
    have hst : s' ⟨x, hx⟩ = t' ⟨x, hx⟩ :=
      congrArg (fun a : LocallyConstant W M => a ⟨x, hxW⟩) hij
    apply LocallyConstant.ext
    intro y
    exact (s'.apply_eq_of_preconnectedSpace y ⟨x, hx⟩).trans
      (hst.trans (t'.apply_eq_of_preconnectedSpace ⟨x, hx⟩ y))
  · intro a
    obtain ⟨V, hxV, t, rfl⟩ := F.exists_germ_eq a
    let t' : LocallyConstant V M := t
    let m : M := t' ⟨x, hxV⟩
    let W : Set V := {y | t' y = m}
    let O : Opens T := ⟨Subtype.val '' W,
      V.2.isOpenEmbedding_subtypeVal.isOpenMap _ (t'.isLocallyConstant.isOpen_fiber m)⟩
    let P := U ⊓ O
    let i : P ⟶ U := homOfLE inf_le_left
    let j : P ⟶ V := homOfLE (fun _ hy => by
      obtain ⟨v, _, rfl⟩ := hy.2
      exact v.property)
    have hxP : x ∈ P := ⟨hx, ⟨⟨x, hxV⟩, rfl, rfl⟩⟩
    let t₀ : LocallyConstant U M := LocallyConstant.const U m
    have he : F.map i.op t₀ = F.map j.op t := by
      apply LocallyConstant.ext
      intro y
      change m = t' (Set.inclusion j.le y)
      obtain ⟨v, hv, hvy⟩ := y.property.2
      have hv' : v = Set.inclusion j.le y := Subtype.ext hvy
      rw [← hv']
      exact hv.symm
    refine ⟨t₀, ?_⟩
    rw [← F.germ_res_apply i x hxP t₀, he, F.germ_res_apply]

/-- On a preconnected open, taking the germ of a section of a constant module
sheaf is bijective. -/
theorem bijective_constantModuleGerm (U : Opens T) [PreconnectedSpace U]
    (x : T) (hx : x ∈ U) :
    Function.Bijective (Presheaf.germ (X := T)
      ((constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M).obj U x hx) := by
  let e := (TopCat.Sheaf.forget (ModuleCat.{u} R) T).mapIso (constantModuleSheafIso T R M)
  let g := Presheaf.germ (X := T)
    ((constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M).obj U x hx
  let g' := (locallyConstantModulePresheaf T R M).germ U x hx
  let h := (Presheaf.stalkFunctor (ModuleCat.{u} R) x).mapIso e
  apply (((ConcreteCategory.isIso_iff_bijective h.hom).mp inferInstance).of_comp_iff' g).mp
  change Function.Bijective ((g ≫ h.hom) : _ ⟶ _)
  rw [show g ≫ h.hom = e.hom.app (op U) ≫ g' from
    Presheaf.stalkFunctor_map_germ U x hx e.hom]
  exact (bijective_locallyConstantModuleGerm T R M U x hx).comp
    ((ConcreteCategory.isIso_iff_bijective (e.hom.app (op U))).mp inferInstance)

/-- Global sections of a constant module sheaf on a connected space are its coefficient module. -/
def connectedConstantSectionsIso [ConnectedSpace T] :
    ((constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M).obj.obj
      (op (⊤ : Opens T)) ≅ M := by
  let x : T := Classical.choice inferInstance
  let const : M →ₗ[R] LocallyConstant (⊤ : Opens T) M := LocallyConstant.constₗ R
  have hb : Function.Bijective const := by
    refine ⟨fun a b h => congrArg (fun s : LocallyConstant (⊤ : Opens T) M => s ⟨x, True.intro⟩) h,
      fun s => ⟨s ⟨x, True.intro⟩, ?_⟩⟩
    let t := LocallyConstant.comap ⟨fun y : T => (⟨y, True.intro⟩ : (⊤ : Opens T)),
      continuous_id.subtype_mk _⟩ s
    ext y
    exact t.apply_eq_of_preconnectedSpace x y.val
  exact ((sheafSections (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj
    (op (⊤ : Opens T))).mapIso (constantModuleSheafIso T R M) ≪≫
      (LinearEquiv.ofBijective const hb).toModuleIso.symm

end TopCat
