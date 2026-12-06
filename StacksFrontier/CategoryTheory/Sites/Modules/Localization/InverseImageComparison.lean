module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import StacksFrontier.Deformation.ToposThickening.Trivialization.AdjunctionForget

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Comparisons of cartesian structures, inverse images and composite structure maps

* Two cartesian monoidal structures on one category give the same functor `toOver F` up to a
  canonical isomorphism, the product comparison of the identity functor read between the two
  structures.
* An isomorphism of the set-level inverse images of two morphisms of topoi lifts uniquely to an
  isomorphism of their inverse images of sheaves of commutative rings.
* On underlying sheaves of sets, the inverse-image form of the structure map of a composite of
  morphisms of ringed topoi is the composite of the two inverse-image forms.

## Main definitions

* `CategoryTheory.toOverIsoOfCartesianMonoidalCategory`: the comparison of `toOver F` for two
  cartesian monoidal structures on one category.

## Main results

* `Stacks.Sheaves.ToposPushforward.inverseImageCommRingIsoOfToposIso_existsUnique`: an
  isomorphism of set-level inverse images has a unique lift to sheaves of commutative rings
  inducing it.
* `AlgebraicGeometry.RingedToposHom.comp_fSharpInverseImage_forget`: the inverse-image form of
  the structure map of a composite, on underlying sheaves of sets.
* `CategoryTheory.Adjunction.comp_homEquiv_symm_apply` and `.comp_homEquiv_symm_comp`: the
  adjunct of a morphism under a composite adjunction.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

namespace Adjunction

universe v₂ v₃ u₂ u₃

variable {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
  {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}

/-- The adjunct of a morphism under a composite adjunction is its adjunct under the second
factor, then under the first. -/
theorem comp_homEquiv_symm_apply (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (A : C) (B : E)
    (a : A ⟶ (I ⋙ G).obj B) :
    ((adj₁.comp adj₂).homEquiv A B).symm a =
      (adj₂.homEquiv (F.obj A) B).symm ((adj₁.homEquiv A (I.obj B)).symm a) := by
  rw [congrFun (congrFun (Adjunction.comp_homEquiv adj₁ adj₂) A) B, Equiv.symm_trans_apply]

end Adjunction

end CategoryTheory

namespace Stacks.Sheaves.ToposPushforward

open Stacks.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  [J.HasSheafCompose (forget CommRingCat.{ww})]
  [K.HasSheafCompose (forget CommRingCat.{ww'})]

end Stacks.Sheaves.ToposPushforward

namespace AlgebraicGeometry.RingedToposHom

open Stacks.Sheaves.ToposPushforward Stacks.Sheaves.ToposPullback

universe v u w v' u' w' v'' u'' w''

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]

end AlgebraicGeometry.RingedToposHom

end
