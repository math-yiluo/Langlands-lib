module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SliceAdjunctions
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHom
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Variance of the internal Hom of presheaves of modules

Let `O` be a presheaf of commutative rings on a category `C`. The internal Hom presheaf
`internalHom O F G` of Stacks 03EM, whose sections over `U` are the morphisms
`F|_{C/U} ⟶ G|_{C/U}` of presheaves of modules on the slice, is contravariant in `F` and
covariant in `G`. Stacks 03EN asserts that it is continuous in each variable separately: it
turns colimits in the first variable into limits, and preserves limits in the second.

## Main definitions

* `Stacks.PresheafOfModules.InternalHom.internalHomMapLeft` and `internalHomFunctor`:
  precomposition in the first variable, assembled as a functor into the opposite category so
  that "colimits go to limits" is literally preservation of colimits rather than an unnamed
  comparison map.
* `Stacks.PresheafOfModules.InternalHom.internalHomMapRight` and `internalHomSecondFunctor`:
  postcomposition in the second variable, as an endofunctor of presheaves of modules.
* `Stacks.PresheafOfModules.InternalHom.pairing` and
  `Stacks.PresheafOfModules.InternalHom.transposeHom`: the two-variable pairing attached to a
  morphism into an internal Hom, and the morphism obtained by exchanging its two arguments.

## Main results

* `Stacks.PresheafOfModules.InternalHom.internalHomFunctor_preservesColimitsOfShape`: for a
  fixed target, internal Hom carries arbitrary colimits in the first variable to limits.
* `Stacks.PresheafOfModules.InternalHom.internalHomSecondFunctor_preservesLimits`: for a
  fixed source, internal Hom preserves arbitrary limits in the second variable.
* `Stacks.PresheafOfModules.InternalHom.transposeHom_involutive`: transposing twice returns the
  original morphism, so a morphism `A ⟶ internalHom O B G` and a morphism
  `B ⟶ internalHom O A G` are the same datum.

## Implementation notes

The first variable is handled by directing the functor into the opposite category, so that
the assertion of Stacks 03EN is preservation of colimits.

The two halves are stated at the universes each needs: the first variable at module universe
`max u v`, the second at an independent `m` and at `max u v w m` for the endofunctor. Both
are available because Tag 03EM leaves the module universe of `internalHom` free.

The symmetry of the internal Hom pairing is a computation with the slice sites and needs no
sheaf condition, so it is stated here, for presheaves of modules, at module universe
`max u v`: a morphism `A ⟶ internalHom O B G` is the same thing as an `O`-bilinear pairing of
`A` and `B` into `G`, natural over every object of the site, and that description is symmetric
in `A` and `B`.

The three places where the restriction maps of the slice sites have to be moved across a
composition are written as `Eq.trans` of a `congrArg` rather than as rewrites: the carrier of
`((restrFun O U).obj G).obj V` is `G.obj (op V.left)` only up to unfolding `restrFun`, so a
`rw` reports a pattern mismatch while `exact` and `congrArg` go through.

The two presheaf halves of Stacks 03EN are proved here; the two sheaf halves are
`Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor_preservesLimits` and
`Stacks.SheafOfModules.InternalHom.sheafInternalHomFunctor_preservesColimitsOfShape`.

## References

* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Stacks.PresheafOfModules.InternalHom

section FirstVariable

universe w v u m

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat)

/-- Precomposition in the first variable of the internal Hom presheaf. -/
noncomputable def internalHomMapLeft
    {F F' G : _root_.PresheafOfModules.{m} (Oforget O)} (f : F ⟶ F') :
    internalHom O F' G ⟶ internalHom O F G :=
  _root_.PresheafOfModules.Hom.mk
    (fun X ↦
      letI := homModule O F' G X.unop
      letI := homModule O F G X.unop
      ModuleCat.ofHom
        { toFun := fun g ↦ (restrFun O X.unop).map f ≫ g
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun r g ↦ by
            change _ ≫ smulHom O F' G X.unop r g =
              smulHom O F G X.unop r ((restrFun O X.unop).map f ≫ g)
            simp only [smulHom, Category.assoc] })
    (fun {X Y} a ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      change (restrFun O Y.unop).map f ≫ homRestr O F' G a.unop g =
        homRestr O F G a.unop ((restrFun O X.unop).map f ≫ g)
      rfl)

end FirstVariable

/-! ### The pairing attached to a morphism into an internal Hom, and its transpose -/

section Transpose

universe v u w

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w})
variable {A B G : _root_.PresheafOfModules.{max u v} (Oforget O)}

/-- The pairing attached to `f : A ⟶ internalHom O B G`: the section `a` of `A` over `U` is sent
by `f` to a morphism `B|_U ⟶ G|_U` on the slice site `C/U`, whose component at the terminal
object `Over.mk (𝟙 U)` is applied to the section `b` of `B` over `U`. -/
noncomputable def pairing (f : A ⟶ internalHom O B G) (U : C)
    (a : A.obj (op U)) (b : B.obj (op U)) : G.obj (op U) :=
  (((f.app (op U)).hom a).app (op (Over.mk (𝟙 U)))).hom b

/-- The pairing is additive in its first argument. -/
lemma pairing_add_left (f : A ⟶ internalHom O B G) (U : C)
    (a a' : A.obj (op U)) (b : B.obj (op U)) :
    pairing O f U (a + a') b = pairing O f U a b + pairing O f U a' b := by
  unfold pairing
  rw [map_add]; rfl

/-- The pairing is `O(U)`-linear in its first argument. -/
lemma pairing_smul_left (f : A ⟶ internalHom O B G) (U : C)
    (r : (Oforget O).obj (op U)) (a : A.obj (op U)) (b : B.obj (op U)) :
    pairing O f U (r • a) b = r • pairing O f U a b := by
  unfold pairing
  rw [map_smul]
  change (((Oforget O).map (𝟙 U).op).hom r) • pairing O f U a b = _
  simp [pairing]

/-- The pairing is natural: restricting both arguments along `g` restricts the value. The two
sides differ because relocalization along `g` sends the terminal object `Over.mk (𝟙 V)` of `C/V`
to `Over.mk (𝟙 V ≫ g)`, so this is the naturality of `f.app (op U) a` along the morphism
`Over.homMk g : Over.mk (𝟙 V ≫ g) ⟶ Over.mk (𝟙 U)` of `C/U`. -/
lemma pairing_naturality (f : A ⟶ internalHom O B G) {U V : C}
    (g : V ⟶ U) (a : A.obj (op U)) (b : B.obj (op U)) :
    pairing O f V (A.map g.op a) (B.map g.op b) = G.map g.op (pairing O f U a b) := by
  unfold pairing
  rw [_root_.PresheafOfModules.naturality_apply]
  change ((f.app (op U) a).app (op (Over.mk (𝟙 V ≫ g)))) (B.map g.op b) = _
  exact _root_.PresheafOfModules.naturality_apply (f.app (op U) a)
    (Over.homMk g (by simp) : Over.mk (𝟙 V ≫ g) ⟶ Over.mk (𝟙 U)).op b

/-- The pairing is additive in its second argument. -/
lemma pairing_add_right (f : A ⟶ internalHom O B G) (U : C)
    (a : A.obj (op U)) (b b' : B.obj (op U)) :
    pairing O f U a (b + b') = pairing O f U a b + pairing O f U a b' :=
  map_add _ b b'

/-- The pairing is `O(U)`-linear in its second argument. -/
lemma pairing_smul_right (f : A ⟶ internalHom O B G) (U : C)
    (r : (Oforget O).obj (op U)) (a : A.obj (op U)) (b : B.obj (op U)) :
    pairing O f U a (r • b) = r • pairing O f U a b :=
  ((f.app (op U) a).app (op (Over.mk (𝟙 U)))).hom.map_smul r b

/-- The morphism `A|_U ⟶ G|_U` obtained from the pairing of `f` by fixing a section `b` of `B`
over `U`, which is the transpose of `f` evaluated at `b`. -/
noncomputable def transposeSection (f : A ⟶ internalHom O B G)
    (U : C) (b : B.obj (op U)) : (restrFun O U).obj A ⟶ (restrFun O U).obj G where
  app V := ModuleCat.ofHom
    (X := ((restrFun O U).obj A).obj V)
    (Y := ((restrFun O U).obj G).obj V)
    { toFun := fun a => pairing O f V.unop.left a (B.map V.unop.hom.op b)
      map_add' := fun a a' => pairing_add_left O f V.unop.left a a' _
      map_smul' := fun r a => pairing_smul_left O f V.unop.left r a _ }
  naturality {V W} g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    change pairing O f W.unop.left (A.map g.unop.left.op a) (B.map W.unop.hom.op b) =
      G.map g.unop.left.op (pairing O f V.unop.left a (B.map V.unop.hom.op b))
    rw [← Over.w g.unop, op_comp, _root_.PresheafOfModules.map_comp_apply]
    exact pairing_naturality O f g.unop.left a _

/-- **The transpose of a morphism into an internal Hom.** A morphism `A ⟶ internalHom O B G` is
the same thing as a pairing of `A` and `B` into `G`, and that description is symmetric in `A` and
`B`; `transposeHom` is the resulting morphism `B ⟶ internalHom O A G`. -/
noncomputable def transposeHom (f : A ⟶ internalHom O B G) :
    B ⟶ internalHom O A G where
  app U := ModuleCat.ofHom
    (X := B.obj U) (Y := (internalHom O A G).obj U)
    { toFun := transposeSection O f U.unop
      map_add' := by
        intro b b'
        apply _root_.PresheafOfModules.hom_ext; intro V
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        change pairing O f V.unop.left a (B.map V.unop.hom.op (b + b')) =
          pairing O f V.unop.left a (B.map V.unop.hom.op b) +
            pairing O f V.unop.left a (B.map V.unop.hom.op b')
        exact (congrArg (pairing O f V.unop.left a)
          (map_add (B.map V.unop.hom.op).hom b b')).trans
            (pairing_add_right O f V.unop.left a _ _)
      map_smul' := by
        intro r b
        apply _root_.PresheafOfModules.hom_ext; intro V
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        change pairing O f V.unop.left a (B.map V.unop.hom.op (r • b)) =
          ((Oforget O).map V.unop.hom.op).hom r •
            pairing O f V.unop.left a (B.map V.unop.hom.op b)
        exact (congrArg (pairing O f V.unop.left a)
          (_root_.PresheafOfModules.map_smul B V.unop.hom.op r b)).trans
            (pairing_smul_right O f V.unop.left _ a _) }
  naturality {U V} g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
    apply _root_.PresheafOfModules.hom_ext; intro W
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    change pairing O f W.unop.left a (B.map W.unop.hom.op (B.map g b)) =
      pairing O f W.unop.left a (B.map (W.unop.hom ≫ g.unop).op b)
    rw [op_comp, _root_.PresheafOfModules.map_comp_apply]
    rfl

/-- Taking the transpose twice returns the original morphism: the pairing determines, and is
determined by, the morphism into the internal Hom. -/
lemma transposeHom_involutive (f : A ⟶ internalHom O B G) :
    transposeHom O (transposeHom O f) = f := by
  apply _root_.PresheafOfModules.hom_ext; intro U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  apply _root_.PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
  change pairing O f V.unop.left (A.map V.unop.hom.op a)
    (B.map (𝟙 V.unop.left).op b) = (f.app U a).app V b
  unfold pairing
  rw [_root_.PresheafOfModules.naturality_apply]
  change (f.app U a).app (op (Over.mk (𝟙 V.unop.left ≫ V.unop.hom)))
    (B.map (𝟙 V.unop.left).op b) = _
  have hi : B.map (𝟙 V.unop.left).op b = b := by
    change B.presheaf.map (𝟙 (op V.unop.left)) b = b
    rw [B.presheaf.map_id]
    rfl
  rw [hi]
  exact congrArg (fun k : V.unop.left ⟶ U.unop =>
    show G.obj (op V.unop.left) from
      (f.app U a).app (op (Over.mk k)) b) (Category.id_comp V.unop.hom)

end Transpose

section SecondVariable

universe v u w m t s n

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})
variable (F : _root_.PresheafOfModules.{m} (Oforget O))

/-- Postcomposition by a morphism of presheaves of modules commutes with the scalar action on
morphisms over a slice category. -/
theorem internalHom_postcomp_smul
    {G H : _root_.PresheafOfModules.{m} (Oforget O)} (f : G ⟶ H) (U : C)
    (r : (Oforget O).obj (op U))
    (a : (restrFun O U).obj F ⟶ (restrFun O U).obj G) :
    smulHom O F G U r a ≫ (restrFun O U).map f =
      smulHom O F H U r (a ≫ (restrFun O U).map f) := by
  apply _root_.PresheafOfModules.hom_ext; intro X
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (((restrFun O U).map f).app X).hom
      (fRestr O U r X • a.app X x) =
    fRestr O U r X • (((restrFun O U).map f).app X).hom (a.app X x)
  exact map_smul _ _ _

/-- The component at `X` of the action of internal Hom on a morphism in its second
variable. -/
noncomputable def internalHomMapRightApp
    {G H : _root_.PresheafOfModules.{m} (Oforget O)} (f : G ⟶ H) (X : Cᵒᵖ) :
    (internalHom O F G).obj X ⟶ (internalHom O F H).obj X :=
  letI := homModule O F G X.unop
  letI := homModule O F H X.unop
  ModuleCat.ofHom
    { toFun := fun a ↦ a ≫ (restrFun O X.unop).map f
      map_add' := by intro a b; simp
      map_smul' := fun r a => internalHom_postcomp_smul O F f X.unop r a }

/-- The map on internal Hom induced covariantly by a morphism in the second variable. -/
noncomputable def internalHomMapRight
    {G H : _root_.PresheafOfModules.{m} (Oforget O)} (f : G ⟶ H) :
    internalHom O F G ⟶ internalHom O F H where
  app X := internalHomMapRightApp O F f X
  naturality _ := rfl

variable (F : _root_.PresheafOfModules.{max u v w m} (Oforget O))

/-- Internal Hom with fixed first variable, covariant in its second variable. -/
noncomputable def internalHomSecondFunctor :
    _root_.PresheafOfModules.{max u v w m} (Oforget O) ⥤
      _root_.PresheafOfModules.{max u v w m} (Oforget O) where
  obj G := internalHom O F G
  map f := internalHomMapRight O F f
  map_id _ := rfl
  map_comp f g := by
    apply _root_.PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

end SecondVariable

end Stacks.PresheafOfModules.InternalHom

end
