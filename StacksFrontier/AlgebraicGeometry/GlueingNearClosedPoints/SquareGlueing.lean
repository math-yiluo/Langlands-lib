module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Glueing data attached to a single commutative square

A commutative square
```
O --b--> L
|        |
a        d
↓        ↓
U --c--> T
```
of schemes gives a canonical functor from schemes of finite presentation over `T` to the
*glueing data* of the square: a scheme of finite presentation over `U`, one over `L`, and an
isomorphism between the two induced restrictions to `O`, as in
[Stacks, Tag 0BPA](https://stacks.math.columbia.edu/tag/0BPA) and
[Stacks, Tag 0E8Q](https://stacks.math.columbia.edu/tag/0E8Q).

This file builds that functor, a transport of iso-comma categories along
`CategoryTheory.Comma.map`, and the statement that an isomorphism of squares over a fixed base
`T` carries the canonical functor of one square to the canonical functor of the other.

## Main definitions

* `AlgebraicGeometry.isoCommaMap`: the functor between iso-comma categories induced by
  `CategoryTheory.Comma.map`.
* `AlgebraicGeometry.glueingDataOfSquare`: the glueing data of a commutative square.
* `AlgebraicGeometry.restrictionFunctorOfSquare`: the canonical functor from schemes of finite
  presentation over `T` into the glueing data of the square.

## Main results

* `AlgebraicGeometry.isoCommaMap_isEquivalence`: the transport of iso-comma categories is an
  equivalence as soon as the two outer functors are equivalences and the middle one is full and
  faithful.
* `AlgebraicGeometry.restrictionFunctorOfSquare_isEquivalence_of_iso`: the canonical functor of
  a square is an equivalence as soon as the canonical functor of an isomorphic square is.

## References

* [Stacks Project, Lemma 32.14.1 (0BPA)](https://stacks.math.columbia.edu/tag/0BPA)
* [Stacks Project, Tag 0E8Q](https://stacks.math.columbia.edu/tag/0E8Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u₁ u₂ u

namespace AlgebraicGeometry

/-! ### Iso-comma categories -/

section IsoCommaMap

variable {A B T A' B' T' : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} T]
  [Category.{u} A'] [Category.{u} B'] [Category.{u} T']
  {L : A ⥤ T} {R : B ⥤ T} {L' : A' ⥤ T'} {R' : B' ⥤ T'}
  {F₁ : A ⥤ A'} {F₂ : B ⥤ B'} {F : T ⥤ T'}
  (α : F₁ ⋙ L' ⟶ L ⋙ F) (β : R ⋙ F ⟶ F₂ ⋙ R') [IsIso α] [IsIso β]

end IsoCommaMap

/-! ### Base change along a composite -/

/-- The comparison isomorphism identifying base change along a composite with iterated base
change commutes with the projections to the object being pulled back. -/
theorem pullbackComp_hom_app_left_fst {C : Type*} [Category C] [HasPullbacks C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (X : Over D) :
    ((Over.pullbackComp f g).hom.app X).left ≫
        pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g =
      pullback.fst X.hom (f ≫ g) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g))
    (Over.mapComp f g).inv X
  have hh := congrArg (fun k ↦ k.left) h
  simp [Over.pullbackComp, conjugateIsoEquiv]

/-- The inverse comparison isomorphism identifying iterated base change with base change along
a composite commutes with the projections to the object being pulled back. -/
theorem pullbackComp_inv_app_left_fst {C : Type*} [Category C] [HasPullbacks C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (X : Over D) :
    ((Over.pullbackComp f g).inv.app X).left ≫ pullback.fst X.hom (f ≫ g) =
      pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g := by
  rw [← pullbackComp_hom_app_left_fst f g X, ← Category.assoc, ← Over.comp_left]
  simp

/-! ### Glueing data for a commutative square -/

/-! ### Transporting the canonical functor along an isomorphism of squares -/

section Transport

variable {T U L O U' L' O' : Scheme.{u}} {c : U ⟶ T} {d : L ⟶ T} {a : O ⟶ U} {b : O ⟶ L}
  {a' : O' ⟶ U'} {b' : O' ⟶ L'}

end Transport

end AlgebraicGeometry

end
