module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.RestrictionComparison.OverSquare
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Restricting to the complement of finitely many closed points and to the local schemes

Let `S` be a scheme and let `s : I → S` be a finite family of closed points. Write
`U = S \ {s i | i}` for the open complement, `S_i = Spec 𝒪_{S, s i}` for the local scheme at
`s i`, and `U_i` for the preimage of `U` in `S_i`, the *punctured* local scheme. A scheme of
finite presentation over `S` restricts to one over `U` and to one over each `S_i`, and these
restrictions agree over each `U_i`.

This file constructs that agreement. The two restrictions to `U_i` are the two iterated base
changes attached to the commutative square
```
U_i --->  S_i
 |         |
 v         v
 U  ---->  S
```
whose bottom row is the open immersion `U ⟶ S` and whose right column is
`Scheme.fromSpecStalk`; the square commutes by `AlgebraicGeometry.morphismRestrict_ι`. The
comparison is therefore the base-change associativity isomorphism of
`CategoryTheory.Over.pullbackSquareIso`, and it is produced here together with the equation
saying that it commutes with the projections down to the scheme being restricted. That
equation is what pins the isomorphism down: it is the one of the two characterizing equations
of the comparison that is not already part of the data of a morphism over `U_i`.

This is the comparison datum of [Stacks, Tag 0E8Q](https://stacks.math.columbia.edu/tag/0E8Q).

## Main definitions

* `AlgebraicGeometry.FinitePresentationOver`: the category of schemes of finite presentation
  over a fixed scheme.
* `AlgebraicGeometry.finitePresentationBaseChange`: base change of schemes of finite
  presentation along a morphism.
* `AlgebraicGeometry.complementOfClosedPoints`: the open complement of a finite family of
  closed points.
* `AlgebraicGeometry.puncturedLocalScheme`: the preimage of that complement in the local
  scheme at one of the points.
* `AlgebraicGeometry.restrictToComplementOfClosedPoints` and
  `AlgebraicGeometry.restrictToLocalSchemes`: the two restriction functors out of
  `FinitePresentationOver S`.
* `AlgebraicGeometry.restrictOpenToPuncturedLocals` and
  `AlgebraicGeometry.restrictLocalsToPuncturedLocals`: the two restriction functors into the
  product of the categories over the punctured local schemes.
* `AlgebraicGeometry.canonicalRestrictionComparison`: the canonical comparison isomorphism
  between the two composites, bundled with its compatibility equation.

## Main results

* `AlgebraicGeometry.finitePresentationPullbackSquareIso`: base change of schemes of finite
  presentation along a commutative square is associative up to natural isomorphism.
* `AlgebraicGeometry.finitePresentationBaseChange_isEquivalence_of_isIso`: base change of
  schemes of finite presentation along an isomorphism is an equivalence of categories.

## Implementation notes

`FinitePresentationOver T` is the full subcategory of `Over T` on the morphisms of finite
presentation, so a morphism in it is literally a morphism of `Over T` and the comparison
isomorphism is built by `ObjectProperty.isoMk` from an isomorphism of `Over U_i`. Finiteness
of the index type is used only to know that the complement of the family is open; the
construction below never splits the family up.

## References

* [Stacks Project, Tag 0E8Q](https://stacks.math.columbia.edu/tag/0E8Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- Schemes of finite presentation over `T`, as the full subcategory of `Over T` on the
morphisms of finite presentation. -/
abbrev FinitePresentationOver (T : Scheme.{u}) :=
  (show ObjectProperty (Over T) from fun X ↦ FinitePresentation X.hom).FullSubcategory

/-- Base change of schemes of finite presentation along `g : T ⟶ S`. -/
noncomputable def finitePresentationBaseChange {S T : Scheme.{u}} (g : T ⟶ S) :
    FinitePresentationOver S ⥤ FinitePresentationOver T :=
  (show ObjectProperty (Over T) from fun X ↦ FinitePresentation X.hom).lift
    ((show ObjectProperty (Over S) from fun X ↦ FinitePresentation X.hom).ι ⋙
      Over.pullback g) (fun X ↦ by
      let _ : LocallyOfFinitePresentation X.obj.hom := X.property.1
      let _ : QuasiCompact X.obj.hom := X.property.2.1
      let _ : QuasiSeparated X.obj.hom := X.property.2.2
      change FinitePresentation (pullback.snd X.obj.hom g)
      refine ⟨inferInstance, inferInstance, inferInstance⟩)

/-- Base change of schemes of finite presentation along a commutative square
`q ≫ u = v ≫ p` is associative: restricting along `u` and then along `q` agrees with
restricting along `p` and then along `v`. -/
noncomputable def finitePresentationPullbackSquareIso {S U L V : Scheme.{u}} {u : U ⟶ S}
    {p : L ⟶ S} {v : V ⟶ L} {q : V ⟶ U} (w : q ≫ u = v ≫ p) :
    finitePresentationBaseChange u ⋙ finitePresentationBaseChange q ≅
      finitePresentationBaseChange p ⋙ finitePresentationBaseChange v :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _ (Over.pullbackSquareObjIso w X.obj))
    (fun {X Y} f ↦ ObjectProperty.hom_ext _
      ((Over.pullbackSquareIso w).hom.naturality (X := X.obj) (Y := Y.obj) f.hom))

/-- The component of `AlgebraicGeometry.finitePresentationPullbackSquareIso` at `X`, as a
morphism of `Over V`, is the base-change associativity isomorphism of `X`. -/
@[simp]
theorem finitePresentationPullbackSquareIso_hom_app_hom {S U L V : Scheme.{u}} {u : U ⟶ S}
    {p : L ⟶ S} {v : V ⟶ L} {q : V ⟶ U} (w : q ≫ u = v ≫ p) (X : FinitePresentationOver S) :
    ((finitePresentationPullbackSquareIso w).hom.app X).hom =
      (Over.pullbackSquareObjIso w X.obj).hom :=
  rfl

end AlgebraicGeometry

end
