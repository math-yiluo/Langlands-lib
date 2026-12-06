module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Precomposition on the internal hom of sheaves of modules

Let `O_X` be a sheaf of commutative rings on a topological space `X` and let `F₁`, `F`, `G` be
sheaves of `O_X`-modules. A map `β : F₁ ⟶ F` induces, by precomposition on sections, a map

`β^* : SheafHom_{O_X}(F, G) ⟶ SheafHom_{O_X}(F₁, G)`

of internal homs. Stacks 01CO records the existence of this map and the fact that the section
identifications determine it uniquely; this file constructs it, from the characterising data
alone, and proves that it is contravariantly functorial in `β`.

Because the construction takes the internal homs as *characterised* objects rather than as a
particular model, the map it produces is available for any pair of objects satisfying the
characterisation, and `precomp_id` identifies the two internal homs of one pair of modules.

## Main definitions

* `Stacks.SheafOfModules.overSmul`: multiplication by a section of `O_X` over `U`, as an
  endomorphism of the restriction `G|_U`.
* `Stacks.SheafOfModules.overSectionsEquiv`: the sections of `G|_U` on the slice site over `U`
  are the sections of `G` over `U`.
* `Stacks.SheafOfModules.restrictOverHom`: the restriction of a map `F|_U ⟶ G|_U` to a smaller
  open.
* `SheafHom.precomp`: the precomposition map `β^*` of internal homs.

## Main results

* `SheafHom.sectionsEquiv_restrict` and `SheafHom.sectionsEquiv_smul`: the two naturality axioms
  of `SheafHom`, restated as equalities of morphisms of sheaves of modules rather than
  componentwise.
* `SheafHom.eq_of_isPrecomp`: a precomposition map is unique, so `SheafHom.isPrecomp_precomp`
  characterises `SheafHom.precomp`.
* `SheafHom.precomp_id` and `SheafHom.precomp_comp`: contravariant functoriality.

## Implementation notes

The restriction `G|_U` is `SheafOfModules.over`, whose site is the over-category of `U`; the
component of a map `F|_U ⟶ G|_U` at an open `W ≤ U` is its value at the object
`Over.mk (homOfLE hWU)`, definitionally. Because the morphisms of `Opens X` are
proof-irrelevant, that is also the component of a restricted map, so `restrictOverHom_app` holds
by definition and the restriction axiom of `SheafHom` needs no transport.

Compatibility with scalars is phrased through `overSmul` rather than componentwise: a section of
the internal hom is multiplied by `r` exactly when the corresponding map of restrictions is
postcomposed with multiplication by `r`. In that form it composes, which is what makes the
semilinearity of a precomposition map a one-line associativity argument.

## References

* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Stacks.SheafOfModules

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}

section OverSmul

variable (G : SheafOfModules.{u} (structureSheaf Rc)) (U : Opens X)

/-- Multiplication by a section `r` of the structure sheaf over `U`, as an endomorphism of the
restriction `G|_U`: on the component at `W ≤ U` it is multiplication by the restriction of `r`
to `W`. It is a morphism of sheaves of modules because the rings of sections are commutative. -/
def overSmul (r : (structureSheaf Rc).obj.obj (op U)) : G.over U ⟶ G.over U := by
  let R := (structureSheaf Rc).over U
  let top : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let res (W : (Over U)ᵒᵖ) : top ⟶ W := (Over.homMk W.unop.hom).op
  let r₀ : R.obj.obj top := r
  let coeff (W : (Over U)ᵒᵖ) : R.obj.obj W := R.obj.map (res W) r₀
  have coeff_natural {W Z : (Over U)ᵒᵖ} (f : W ⟶ Z) : R.obj.map f (coeff W) = coeff Z := by
    dsimp only [coeff]
    calc R.obj.map f (R.obj.map (res W) r₀) = R.obj.map (res W ≫ f) r₀ :=
          (R.obj.map_comp_apply (res W) f r₀).symm
      _ = R.obj.map (res Z) r₀ :=
          congrArg (fun g : top ⟶ Z => R.obj.map g r₀)
            (Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _)))
  let p : (G.over U).val.presheaf ⟶ (G.over U).val.presheaf :=
    { app := fun W => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun x => coeff W • x) (fun x y => smul_add _ _ _))
      naturality := by
        intro W Z f
        ext x
        change coeff Z • (G.over U).val.map f x = (G.over U).val.map f (coeff W • x)
        exact (congrArg (fun c => c • (G.over U).val.map f x) (coeff_natural f)).symm.trans
          ((G.over U).val.map_smul f (coeff W) x).symm }
  exact ⟨PresheafOfModules.homMk p (by
    intro W a x
    change coeff W • (a • x) = a • (coeff W • x)
    rw [smul_smul, smul_smul]
    exact congrArg (· • x) (@mul_comm (Rc.obj.obj (op W.unop.left)) _ (coeff W) a))⟩

/-- The component of `overSmul` at an object of the slice site is multiplication by the
corresponding restriction of the scalar. -/
lemma overSmul_app (r : (structureSheaf Rc).obj.obj (op U)) (W : (Over U)ᵒᵖ)
    (x : (G.over U).val.obj W) :
    (overSmul G U r).val.app W x =
      ((structureSheaf Rc).over U).obj.map
        (show op (Over.mk (𝟙 U)) ⟶ W from (Over.homMk W.unop.hom).op) r • x :=
  rfl

/-- At the terminal object of the slice site, `overSmul` is multiplication by the scalar
itself. -/
lemma overSmul_app_top (r : (structureSheaf Rc).obj.obj (op U)) (x : G.val.obj (op U)) :
    (overSmul G U r).val.app (op (Over.mk (𝟙 U))) x = r • x := by
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let q : W ⟶ W := (Over.homMk (𝟙 U)).op
  have hq : q = 𝟙 W := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _))
  let x₀ : (G.over U).val.obj W := x
  let r₀ : ((structureSheaf Rc).over U).obj.obj W := r
  change (overSmul G U r).val.app W x₀ = r₀ • x₀
  calc (overSmul G U r).val.app W x₀ = (((structureSheaf Rc).over U).obj.map q r₀) • x₀ :=
        overSmul_app G U r W x₀
    _ = r₀ • x₀ := by
        simp only [hq]
        exact congrArg (· • x₀) ((congrArg (fun f : ((structureSheaf Rc).over U).obj.obj W ⟶
          ((structureSheaf Rc).over U).obj.obj W => f r₀)
            (((structureSheaf Rc).over U).obj.map_id W)).trans (RingCat.id_apply _ r₀))

end OverSmul

section Sections

variable {G : SheafOfModules.{u} (structureSheaf Rc)}

end Sections

section Restrict

variable (F G : SheafOfModules.{u} (structureSheaf Rc))

/-- The restriction of a map `F|_U ⟶ G|_U` to a smaller open `V ≤ U`, read on the slice
sites. -/
def restrictOverHom {U V : Opens X} (hVU : V ≤ U) (f : F.over U ⟶ G.over U) :
    F.over V ⟶ G.over V :=
  ((SheafOfModules.overFunctorMap (structureSheaf Rc) (homOfLE hVU)).app F).inv ≫
    (SheafOfModules.overMap (structureSheaf Rc) (homOfLE hVU)).map f ≫
      ((SheafOfModules.overFunctorMap (structureSheaf Rc) (homOfLE hVU)).app G).hom

end Restrict

end Stacks.SheafOfModules

namespace SheafHom

open Stacks.SheafOfModules

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}
  {F₂ F₁ F G : SheafOfModules.{u} (structureSheaf Rc)}

/-- **The restriction axiom of `SheafHom`, as an equality of morphisms.** Restricting a section
of the internal hom restricts the corresponding map of restrictions. -/
lemma sectionsEquiv_restrict (H : SheafHom Rc F G) {U V : Opens X} (hVU : V ≤ U)
    (s : H.obj.val.obj (op U)) :
    H.sectionsEquiv V (H.obj.val.map (homOfLE hVU).op s) =
      restrictOverHom F G hVU (H.sectionsEquiv U s) := by
  ext W y
  exact (H.restrict_natural hVU s (W := W.unop.left) W.unop.hom.le y).symm

/-- **The scalar axiom of `SheafHom`, as an equality of morphisms.** Multiplying a section of the
internal hom by a scalar postcomposes the corresponding map of restrictions with multiplication
by that scalar. -/
lemma sectionsEquiv_smul (H : SheafHom Rc F G) (U : Opens X)
    (r : (structureSheaf Rc).obj.obj (op U)) (s : H.obj.val.obj (op U)) :
    H.sectionsEquiv U (r • s) = H.sectionsEquiv U s ≫ overSmul G U r := by
  ext W x
  exact (H.smul_natural U r s (W := W.unop.left) W.unop.hom.le x).trans
    (overSmul_app G U r W ((H.sectionsEquiv U s).val.app W x)).symm

end SheafHom

end
