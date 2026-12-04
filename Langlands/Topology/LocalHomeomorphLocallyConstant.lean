import Langlands.Topology.LocalHomeomorphPoints
import Langlands.Geometry.EtaleGodement
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Constant module sheaves on the site of local homeomorphisms -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace TopCat.LocalHomeomorphOver

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (B : TopCat.{u}) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "J" => topology B

/-- The locally constant module-valued functions on the domain of a local homeomorphism. -/
def locallyConstantPresheaf (M : Mod) : B.LocalHomeomorphOverᵒᵖ ⥤ Mod where
  obj U := ModuleCat.of R (LocallyConstant U.unop.left M)
  map f := ModuleCat.ofHom
    { toFun := LocallyConstant.comap f.unop.left.hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := by ext s x; rfl
  map_comp _ _ := by ext s x; rfl

/-- Locally constant functions glue along jointly surjective families of local homeomorphisms. -/
theorem locallyConstantPresheaf_isSheaf (M : Mod) :
    CategoryTheory.Presheaf.IsSheaf J (locallyConstantPresheaf B R M) := by
  intro E U S hS s hs
  let P := locallyConstantPresheaf B R M
  let t {W : B.LocalHomeomorphOver} (g : W ⟶ U) (hg : S g) (e : E) :
      LocallyConstant W.left M :=
    (show E ⟶ P.obj (op W) from s g hg) e
  choose V f hf y hy using (mem_topology_iff.mp hS)
  let value (e : E) (x : U.left) : M := t (f x) (hf x) e (y x)
  have value_on_arrow {W : B.LocalHomeomorphOver} (g : W ⟶ U) (hg : S g)
      (e : E) (w : W.left) : value e (g.left w) = t g hg e w := by
    let x := g.left w
    have hb := (IsPullback.of_hasPullback (f x) g).map (points B)
    obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback hb (y x) w (hy x)
    have he := hs (pullback.fst (f x) g) (pullback.snd (f x) g) (hf x) hg pullback.condition
    have eq := congrArg (fun k : E ⟶ P.obj (op (pullback (f x) g)) =>
        (show LocallyConstant (pullback (f x) g).left M from k e) z) he
    change t (f x) (hf x) e ((pullback.fst (f x) g).left z) =
      t g hg e ((pullback.snd (f x) g).left z) at eq
    change (pullback.fst (f x) g).left z = y x at hz₁
    change (pullback.snd (f x) g).left z = w at hz₂
    rw [hz₁, hz₂] at eq
    exact eq
  have hLC (e : E) : IsLocallyConstant (value e) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨N, hN, hx, hval⟩ := (t (f x) (hf x) e).isLocallyConstant.exists_open (y x)
    refine ⟨(f x).left '' N, (isLocalHomeomorph_left (f x)).isOpenMap _ hN,
      ⟨y x, hx, hy x⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [value_on_arrow (f x) (hf x)]
    exact hval z hz
  let a : E ⟶ P.obj (op U) := ModuleCat.ofHom
    { toFun := fun e => (⟨value e, hLC e⟩ : LocallyConstant U.left M)
      map_add' e e' := by
        refine LocallyConstant.ext fun x => ?_
        have h := (show E ⟶ P.obj (op (V x)) from s (f x) (hf x)).hom.map_add e e'
        exact congrArg (fun m : LocallyConstant (V x).left M => m (y x)) h
      map_smul' r e := by
        refine LocallyConstant.ext fun x => ?_
        have h := (show E ⟶ P.obj (op (V x)) from s (f x) (hf x)).hom.map_smul r e
        exact congrArg (fun m : LocallyConstant (V x).left M => m (y x)) h }
  refine ⟨a, ?_, ?_⟩
  · intro W g hg
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun e => LocallyConstant.ext fun w => ?_
    exact value_on_arrow g hg e w
  · intro a' ha'
    let a'' : E ⟶ P.obj (op U) := a'
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun e => LocallyConstant.ext fun x => ?_
    have h := congrArg (fun k : E ⟶ P.obj (op (V x)) =>
      (show LocallyConstant (V x).left M from k e) (y x)) (ha' (f x) (hf x))
    change (show LocallyConstant U.left M from a'' e) ((f x).left (y x)) = value e x at h
    rw [hy x] at h
    exact h

/-- The sheaf of locally constant module-valued functions, functorial in the module. -/
def locallyConstantSheaf : Mod ⥤ CategoryTheory.Sheaf J Mod where
  obj M := ⟨locallyConstantPresheaf B R M, locallyConstantPresheaf_isSheaf B R M⟩
  map f := ⟨{
    app U := ModuleCat.ofHom
      { toFun := fun g => g.map f
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    naturality _ _ _ := by ext s; rfl }⟩
  map_id _ := by ext U s; rfl
  map_comp _ _ := by ext U s; rfl

/-- Send a constant value to the corresponding locally constant function. -/
def constToLocallyConstant (M : Mod) : (Functor.const _).obj M ⟶
    ((locallyConstantSheaf B R).obj M).obj where
  app U := ModuleCat.ofHom
    { toFun := LocallyConstant.const U.unop.left
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  naturality _ _ _ := by ext s; rfl

private instance : HasSheafify J Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology B) J
    (opensInclusion B)

private theorem constToLocallyConstant_W (M : Mod) : (J).W (constToLocallyConstant B R M) := by
  let f := constToLocallyConstant B R M
  have : CategoryTheory.Presheaf.IsLocallyInjective J f := by
    refine ⟨fun {U} a b h => mem_topology_iff.mpr (fun x => ?_)⟩
    have e : a = b := congrArg (fun g : LocallyConstant U.unop.left M => g x) h
    subst b
    exact ⟨U.unop, 𝟙 _, rfl, x, rfl⟩
  have : CategoryTheory.Presheaf.IsLocallySurjective J f := by
    refine ⟨fun {U} s => mem_topology_iff.mpr (fun x => ?_)⟩
    let s' : LocallyConstant U.left M := s
    obtain ⟨N, hN, hx, hconst⟩ := s'.isLocallyConstant.exists_open x
    let j : TopCat.of N ⟶ U.left := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let V : B.LocalHomeomorphOver := MorphismProperty.Over.mk ⊤ (j ≫ U.hom)
      (U.prop.comp hN.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    let i : V ⟶ U := MorphismProperty.Over.homMk j rfl
    refine ⟨V, i, ⟨s' x, ?_⟩, ⟨x, hx⟩, rfl⟩
    refine LocallyConstant.ext fun y => ?_
    exact (hconst y.val y.property).symm
  have : (forget Mod).IsCorepresentable :=
    (Langlands.Geometry.EtaleGodement.moduleForgetCorepresentable R).isCorepresentable
  have : (J).HasSheafCompose (forget Mod) := inferInstance
  apply ((isConservativeFamilyOfPoints B).W_iff f).mpr
  intro p
  rw [← isIso_iff_of_reflects_iso _ (forget Mod), isIso_iff_bijective]
  exact p.obj.toPresheafFiber_map_bijective f

/-- The constant sheaf on the local-homeomorphism site has these locally constant sections. -/
def constantSheafLocallyConstantIso : constantSheaf J Mod ≅ locallyConstantSheaf B R :=
  NatIso.ofComponents (fun M => by
    have : IsIso ((presheafToSheaf J Mod).map (constToLocallyConstant B R M)) :=
      (GrothendieckTopology.W_iff _ _).mp (constToLocallyConstant_W B R M)
    exact asIso ((presheafToSheaf J Mod).map (constToLocallyConstant B R M)) ≪≫
      asIso ((sheafificationAdjunction J Mod).counit.app ((locallyConstantSheaf B R).obj M)))
    (by
      intro M N f
      change (presheafToSheaf J Mod).map ((Functor.const _).map f) ≫
          ((presheafToSheaf J Mod).map (constToLocallyConstant B R N) ≫ _) =
        ((presheafToSheaf J Mod).map (constToLocallyConstant B R M) ≫ _) ≫
          (locallyConstantSheaf B R).map f
      have h : (Functor.const _).map f ≫ constToLocallyConstant B R N =
          constToLocallyConstant B R M ≫
            (sheafToPresheaf J Mod).map ((locallyConstantSheaf B R).map f) := by
        ext U x
        rfl
      rw [asIso_hom, asIso_hom, Category.assoc, ← (sheafificationAdjunction J Mod).counit_naturality,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h])

end TopCat.LocalHomeomorphOver
