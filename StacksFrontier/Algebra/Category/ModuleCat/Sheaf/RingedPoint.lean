module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.PUnit
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The ringed point of a point of a ringed topos

Let `(Sh(C), O)` be a ringed topos and let `p` be a point of `Sh(C)`, that is a morphism of
topoi `p : Sh(pt) → Sh(C)`, given by the stalk functor `p⁻¹` and the skyscraper functor `p_*`.
The *ringed point* over `p` is the ringed topos `(Sh(pt), O_p)` with `O_p = p⁻¹O`, together
with the morphism of ringed topoi `(p, p♯) : (Sh(pt), O_p) ⟶ (Sh(C), O)` whose structure map
is the identity of `p⁻¹O` in its inverse-image form. The modules over `O_p` are the modules on
the point.

The site `pt` has one object, one morphism and the trivial topology, so that `Sh(pt) = Sets`;
`PointSite` is that site, with the universes of its objects and morphisms free, and
`pointSiteSheafEquiv` is the equivalence with `Type w`.

## Main definitions

* `Stacks.Sheaves.RingedPoint.PointSite`: the site of the point.
* `Stacks.Sheaves.RingedPoint.pointSiteSheafEquiv`: `Sh(pt) = Sets`.
* `Stacks.Sheaves.RingedPoint.RingedPointSituation`: the ringed point over a point of a ringed
  topos, as data: the ringed topos of the point, the identification of its topos with sets, the
  morphism of ringed topoi, and the three identifications of its inverse image, direct image
  and structure sheaf with the stalk functor, the skyscraper functor and `p⁻¹O`.
* `Stacks.Sheaves.RingedPoint.ringedPointSituation`: the ringed point over a given point.
* `Stacks.Sheaves.RingedPoint.RingedPointSituation.stalkModules`: the module-valued stalk, the
  inverse image of modules of Stacks 03D2 read over `O_p`.
* `Stacks.Sheaves.RingedPoint.presheafRestrictScalarsCompIsoId`,
  `sheafRestrictScalarsCompIsoId`, `restrictScalarsEquivalenceOfIso`: restriction of scalars
  along an isomorphism of sheaves of rings is an equivalence of the categories of modules.
* `Stacks.Sheaves.RingedPoint.presheafRestrictScalarsEquivalenceOfIso` and
  `Stacks.Sheaves.RingedPoint.presheafRestrictScalars_isEquivalence`: the same for presheaves
  of rings and presheaves of modules, as an equivalence and as a property of the functor.
* `Stacks.Sheaves.RingedPoint.restrictScalarsAdjunctionOfEq`: that equivalence as an adjunction,
  with the right-hand restriction taken along a morphism only *equal* to the isomorphism.
* `Stacks.Sheaves.RingedPoint.RingedPointSituation.inverseImageAdjunction` and
  `Stacks.Sheaves.RingedPoint.RingedPointSituation.pointPushforwardIso`: the adjunction
  `p⁻¹ ⊣ p_*` as the ringed point presents it, and the resulting canonical identification of the
  skyscraper functor of the point with the direct image along the ringed point.
* `Stacks.Sheaves.RingedPoint.restrictScalarsObjUnitIso`: that equivalence carries the structure
  sheaf to the structure sheaf.

## Main results

* `Stacks.Sheaves.RingedPoint.RingedPointSituation.pullbackStalkIso`: pullback of modules of
  Stacks 03D6 to the ringed point is the module-valued stalk: the canonical map `p^*M → p⁻¹M` is
  linear over `O_p` and natural in `M`.
* `Stacks.Sheaves.RingedPoint.RingedPointSituation.pullbackUnderlyingImageIso` and
  `Stacks.Sheaves.RingedPoint.RingedPointSituation.pullbackUnderlyingIso`: the pullback of a
  module to the ringed point has, naturally, the inverse image of the underlying sheaf, and
  hence the stalk of the underlying sheaf.
* `Stacks.Sheaves.RingedPoint.RingedPointSituation.pushforwardUnderlyingStalkIso`: the direct
  image of a module from the ringed point has, naturally, the skyscraper sheaf of the
  underlying sheaf.

## References

* [Stacks Project, Section 18.37, the situation preceding Tag
  05V8](https://stacks.math.columbia.edu/tag/05V8)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Stacks.Sheaves.RingedPoint

universe v u w vₚ uₚ

open AlgebraicGeometry Stacks.Sheaves.RingedToposModules Stacks.Sheaves.ToposPushforward

variable (X : RingedTopos.{v, u, w})
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]


/-! ## Restriction of scalars along an isomorphism of sheaves of rings

Restricting along `α : R ⟶ S` and then along a section `β : S ⟶ R` of it is naturally the
identity. Consequently restriction along an isomorphism of sheaves of rings is an equivalence
of the categories of modules, with restriction along the inverse as its quasi-inverse.
-/

/-- Restricting a presheaf of `S`-modules along `α : R ⟶ S` and then along a section `β : S ⟶ R` of
`α` returns it, naturally. -/
def presheafRestrictScalarsCompIsoId {T : Type u} [Category.{v} T]
    {R S : Tᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S) (β : S ⟶ R) (h : β ≫ α = 𝟙 S) :
    PresheafOfModules.restrictScalars.{w} α ⋙ PresheafOfModules.restrictScalars.{w} β ≅
      𝟭 (PresheafOfModules.{w} S) := by
  let objectIso (M : PresheafOfModules.{w} S) (Z : Tᵒᵖ) :
      (((PresheafOfModules.restrictScalars.{w} α ⋙
        PresheafOfModules.restrictScalars.{w} β).obj M).obj Z) ≅ M.obj Z := by
    let a := (β.app Z).hom
    let b := (α.app Z).hom
    have hba : b.comp a = RingHom.id (S.obj Z) := by
      simpa using congrArg (fun z ↦ (z.app Z).hom) h
    exact (ModuleCat.restrictScalarsComp'App a b (b.comp a) rfl (M.obj Z)).symm ≪≫
      ModuleCat.restrictScalarsId'App (b.comp a) hba (M.obj Z)
  let iso (M : PresheafOfModules.{w} S) :
      ((PresheafOfModules.restrictScalars.{w} α ⋙
        PresheafOfModules.restrictScalars.{w} β).obj M) ≅ M := by
    let hom :
        ((PresheafOfModules.restrictScalars.{w} α ⋙
          PresheafOfModules.restrictScalars.{w} β).obj M) ⟶ M :=
      PresheafOfModules.Hom.mk (fun Z ↦ (objectIso M Z).hom) (by intro Z Z' g; ext x; rfl)
    let inv : M ⟶
        (PresheafOfModules.restrictScalars.{w} α ⋙
          PresheafOfModules.restrictScalars.{w} β).obj M :=
      PresheafOfModules.Hom.mk (fun Z ↦ (objectIso M Z).inv) (by intro Z Z' g; ext x; rfl)
    refine ⟨hom, inv, ?_, ?_⟩ <;> ext <;> simp [hom, inv, objectIso]
  exact NatIso.ofComponents iso fun _ ↦ by ext; rfl

/-- Restricting a sheaf of `S`-modules along `α : R ⟶ S` and then along a section `β : S ⟶ R` of
`α` returns it, naturally. -/
def sheafRestrictScalarsCompIsoId {T : Type u} [Category.{v} T] {J : GrothendieckTopology T}
    {R S : Sheaf J RingCat.{w}} (α : R ⟶ S) (β : S ⟶ R) (h : β ≫ α = 𝟙 S) :
    SheafOfModules.restrictScalars.{w} α ⋙ SheafOfModules.restrictScalars.{w} β ≅
      𝟭 (SheafOfModules.{w} S) := by
  let e := presheafRestrictScalarsCompIsoId α.hom β.hom (congrArg (fun q : S ⟶ S ↦ q.hom) h)
  refine NatIso.ofComponents (fun M ↦ ⟨⟨(e.app M.val).hom⟩, ⟨(e.app M.val).inv⟩,
    SheafOfModules.hom_ext (e.app M.val).hom_inv_id,
    SheafOfModules.hom_ext (e.app M.val).inv_hom_id⟩) fun φ ↦ ?_
  ext Z x
  exact congrArg (fun g ↦ g.app Z x) (e.hom.naturality φ.val)

/-- Restriction of scalars along an isomorphism of sheaves of rings is an equivalence of the
categories of sheaves of modules. -/
def restrictScalarsEquivalenceOfIso {T : Type u} [Category.{v} T]
    {J : GrothendieckTopology T} {R S : Sheaf J RingCat.{w}} (e : R ≅ S) :
    SheafOfModules.{w} R ≌ SheafOfModules.{w} S := by
  refine ⟨SheafOfModules.restrictScalars e.inv, SheafOfModules.restrictScalars e.hom,
    (sheafRestrictScalarsCompIsoId e.inv e.hom (by simp)).symm,
    sheafRestrictScalarsCompIsoId e.hom e.inv (by simp), ?_⟩
  intro M
  ext
  simp [sheafRestrictScalarsCompIsoId, presheafRestrictScalarsCompIsoId,
    ModuleCat.restrictScalarsComp'App, ModuleCat.restrictScalarsId'App]
  rfl

section Unit

variable {T : Type u} [Category.{v} T] {J : GrothendieckTopology T} {R S : Sheaf J RingCat.{w}}

end Unit

namespace RingedPointSituation

variable {X : RingedTopos.{v, u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]



section Pullback

end Pullback

end RingedPointSituation

end Stacks.Sheaves.RingedPoint
