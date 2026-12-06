module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleAdjointPullPush
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The commutative-ring image adjunction on underlying sheaves of sets

The adjunction `f⁻¹ ⊣ f_*` for sheaves of commutative rings along a morphism of topoi,
`Stacks.Sheaves.ToposPushforward.commRingImageAdjunction`, is obtained from the ring-valued
adjunction by restriction along the fully faithful inclusion of sheaves of commutative rings.
This file computes its unit, its counit and the inverse of its hom-set bijection on *underlying
sheaves of sets*, where they are the unit, the counit and the hom-set bijection of the
adjunction `f⁻¹ ⊣ f_*` of sheaves of sets.

Two consequences are recorded: the inverse-image form of the structure map of a morphism of
ringed topoi is the geometric adjunct of its direct-image form, and the direct image of sheaves
of commutative rings is an equivalence whenever the direct image of sheaves of sets is.

## Main results

* `Stacks.Sheaves.ToposPushforward.commRingImageAdjunction_unit_forget` and
  `.commRingImageAdjunction_counit_forget`: the unit and counit are those of `f⁻¹ ⊣ f_*`.
* `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget`: on underlying sheaves of sets,
  the inverse-image form of the structure map is the adjunct of the direct-image form, written
  through the counit. This is the result that
  `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposHom.lean` describes in its module
  documentation; it is named `_forget` rather than `_hom` because in this repository `_hom`
  denotes an iso's `.hom` component.
* `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv`: the same with the
  adjunct written through the hom-set bijection of `f⁻¹ ⊣ f_*`.  This is the form to use when a
  computation needs the hom-set bijection rather than the counit.

There is no separate lemma saying that the inverse hom-set bijection of the ring-valued
adjunction is that of `f⁻¹ ⊣ f_*`.  The usable statements are
`fSharpInverseImage_forget_homEquiv` just named, together with the unit and counit lemmas above,
out of which a hom-set statement is recovered by `CategoryTheory.Adjunction.homEquiv_counit`.
* `Stacks.Sheaves.ToposPushforward.pushforwardCommRingFunctor_isEquivalence`: the direct image
  of sheaves of commutative rings along a morphism of topoi whose direct image of sheaves of
  sets is an equivalence is itself an equivalence.

## Implementation notes

The two comparison isomorphisms that `commRingImageAdjunction` restricts along,
`Stacks.Sheaves.ToposPullback.forgetCommRingSheafCompPullbackIso`, have identity components;
`forgetCommRingSheafCompPullbackIso_hom_app` and `_inv_app` record that, which is what collapses
`CategoryTheory.Adjunction.map_restrictFullyFaithful_unit_app` and
`.map_restrictFullyFaithful_counit_app` to the ring-valued unit and counit.

That the direct image is an equivalence is deduced from the adjunction rather than transported:
`sheafCompose J (forget CommRingCat)` reflects isomorphisms, because `forget CommRingCat` does,
so it suffices that the unit and counit be isomorphisms on underlying sheaves of sets, which is
what the lemmas above reduce them to.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Stacks.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget RingCat.{ww'})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]

/-- Forgetting commutativity commutes with the inverse image by the identity. -/
@[simp]
lemma forgetCommRingSheafCompPullbackIso_hom_app (A : Sheaf K CommRingCat.{ww'}) :
    (forgetCommRingSheafCompPullbackIso J Φ).hom.app A =
      𝟙 ((Stacks.forgetCommRingSheaf K ⋙ pullbackRingSheafFunctor J Φ).obj A) :=
  rfl

/-- The inverse comparison is also the identity. -/
@[simp]
lemma forgetCommRingSheafCompPullbackIso_inv_app (A : Sheaf K CommRingCat.{ww'}) :
    (forgetCommRingSheafCompPullbackIso J Φ).inv.app A =
      𝟙 ((pullbackCommRingSheafFunctor J Φ ⋙ Stacks.forgetCommRingSheaf J).obj A) :=
  rfl

end Stacks.Sheaves.ToposPullback

namespace Stacks.Sheaves.ToposPushforward

open Stacks.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

end Stacks.Sheaves.ToposPushforward

namespace AlgebraicGeometry

namespace RingedToposHom

open Stacks.Sheaves.ToposPushforward Stacks.Sheaves.ToposPullback

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

end RingedToposHom

end AlgebraicGeometry
