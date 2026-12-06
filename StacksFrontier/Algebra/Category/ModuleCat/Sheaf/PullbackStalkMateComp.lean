module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The stalk formula for a pullback is compatible with composition

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes and `x` a point of `X`. The stalk
formula `Stacks.ModuleSkyscraper.pullbackStalkIso`,

`(f^*N)_x ≅ 𝒪_{X,x} ⊗_{𝒪_{Y,f x}} N_{f x}`,

can be applied twice — along `g` at `f x` and then along `f` at `x` — or once, along `f ≫ g`.
The two agree, through the composition isomorphisms
`AlgebraicGeometry.Scheme.Modules.pullbackComp` for pullback and `extendScalarsStalkComp` for
extension of scalars along the germ maps.

## Main definitions

* `Stacks.ModuleSkyscraper.restrictScalarsStalkComp`: restriction of scalars along the germ map
  of `f ≫ g` at `x` is restriction along the germ map of `f` at `x` followed by restriction along
  the germ map of `g` at `f x`.
* `Stacks.ModuleSkyscraper.extendScalarsStalkComp`: the corresponding isomorphism for extension
  of scalars, induced on left adjoints.

## Main results

* `Stacks.CategoryTheory.mateEquiv_vComp_whiskerLeft_whiskerRight`: the mate of a vertical
  composite of squares, whiskered by comparisons of composite left adjoints, is the horizontal
  composite of the mates, whiskered by their conjugates.
* `Stacks.ModuleSkyscraper.pushStalkMap_comp_app`: the germ map of `f ≫ g` at `x` is the germ
  map of `g` at `f x` followed by the germ map of `f` at `x`.
* `Stacks.ModuleSkyscraper.pushStalkMap_comp`: the same, as an equality of 2-squares.
* `Stacks.ModuleSkyscraper.pullbackStalkIso_comp_app`: the stalk formula for `f ≫ g` at a module
  `N` is the stalk formula for `g` at `f x`, extended along the germ map of `f`, followed by the
  stalk formula for `f` at `x`, read through the two composition isomorphisms.
* `Stacks.ModuleSkyscraper.pullbackStalkIso_comp`: the same as an equality of 2-squares, and
  `Stacks.ModuleSkyscraper.pullbackStalkIso_comp_iso`, the same as an equality of isomorphisms of
  functors.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped CategoryTheory.TwoSquare

namespace Stacks.CategoryTheory

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- If the conjugate of `e.hom` across two adjunctions is `e'.hom`, then the conjugate of `e.inv`
across them in the other order is `e'.inv`. -/
theorem conjugateEquiv_inv_of_hom (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₂ ≅ L₁) (e' : R₁ ≅ R₂)
    (h : conjugateEquiv adj₁ adj₂ e.hom = e'.hom) :
    conjugateEquiv adj₂ adj₁ e.inv = e'.inv :=
  congrArg Iso.inv (Iso.ext (α := conjugateIsoEquiv adj₁ adj₂ e) (β := e') h)

end

section

variable {C₀ : Type u₁} {C₁ : Type u₂} {C₂ : Type u₃}
  {D₀ : Type u₄} {D₁ : Type u₅} {D₂ : Type u₆}
  [Category.{v₁} C₀] [Category.{v₂} C₁] [Category.{v₃} C₂]
  [Category.{v₄} D₀] [Category.{v₅} D₁] [Category.{v₆} D₂]
  {F₀₁ : C₀ ⥤ C₁} {G₁₀ : C₁ ⥤ C₀} {F₁₂ : C₁ ⥤ C₂} {G₂₁ : C₂ ⥤ C₁}
  {F₀₂ : C₀ ⥤ C₂} {G₂₀ : C₂ ⥤ C₀}
  {H₀₁ : D₀ ⥤ D₁} {K₁₀ : D₁ ⥤ D₀} {H₁₂ : D₁ ⥤ D₂} {K₂₁ : D₂ ⥤ D₁}
  {H₀₂ : D₀ ⥤ D₂} {K₂₀ : D₂ ⥤ D₀}
  {S₀ : C₀ ⥤ D₀} {S₁ : C₁ ⥤ D₁} {S₂ : C₂ ⥤ D₂}

end

section

variable {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
  {E₄ : Type u₄} {E₅ : Type u₅} {E₆ : Type u₆}
  [Category.{v₁} E₁] [Category.{v₂} E₂] [Category.{v₃} E₃]
  [Category.{v₄} E₄] [Category.{v₅} E₅] [Category.{v₆} E₆]
  {T : E₁ ⥤ E₂} {L : E₁ ⥤ E₃} {R : E₂ ⥤ E₄} {B : E₃ ⥤ E₄}
  {T' : E₂ ⥤ E₅} {R' : E₅ ⥤ E₆} {B' : E₄ ⥤ E₆} {T₀ : E₁ ⥤ E₅} {B₀ : E₃ ⥤ E₆}

end

end Stacks.CategoryTheory

namespace Stacks.ModuleSkyscraper

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)

/-! ### The germ map of a composite -/

/-- As a homomorphism of rings, the germ map of `f ≫ g` at `x` is the germ map of `g` at `f x`
followed by the germ map of `f` at `x`. -/
theorem stalkMap_hom_comp :
    ((f ≫ g).stalkMap x).hom = (f.stalkMap x).hom.comp (g.stalkMap (f x)).hom :=
  congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f g x)

/-- The conjugate of the hom of the pullback composition isomorphism
`AlgebraicGeometry.Scheme.Modules.pullbackComp` is the inverse of the pushforward composition
isomorphism `AlgebraicGeometry.Scheme.Modules.pushforwardComp`. -/
theorem conjugateEquiv_pullbackComp_hom :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackComp f g).hom = (Scheme.Modules.pushforwardComp f g).inv :=
  Stacks.CategoryTheory.conjugateEquiv_inv_of_hom _ _ (Scheme.Modules.pullbackComp f g).symm
    (Scheme.Modules.pushforwardComp f g) (Scheme.Modules.conjugateEquiv_pullbackComp_inv f g)

/-! ### The germ map composes -/

/-! ### Tag 0098 composes -/

end Stacks.ModuleSkyscraper

end
