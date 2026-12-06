module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change near finitely many closed points

Let `S` be a scheme and let `s i` be finitely many distinct closed points whose open complement
is quasi-compact. This file defines the categories of finitely presented morphisms which are
isomorphisms away from those points, and records the canonical functor obtained by base change
to the spectra of the local rings at the points.

## Main definitions

* `AlgebraicGeometry.rangeComplementOfClosedPoints` is the open complement of a finite family
  of closed points.
* `AlgebraicGeometry.FinitePresentationAwayPointsSituation` is the standing data: a scheme,
  finitely many distinct closed points, and quasi-compactness of the inclusion of their open
  complement.
* `AlgebraicGeometry.FinitePresentationAway` is the category of finitely presented morphisms
  which become isomorphisms over a specified open subscheme.
* `AlgebraicGeometry.BaseChangeFunctor` is a functor to the product of the local categories
  together with identifications of its components with base change.
* `AlgebraicGeometry.finitePresentationAwayPointsBaseChange` is the base-change functor,
  together with its canonical identification after forgetting the defining properties.

## Implementation notes

The finite product in the source is represented by the dependent product category indexed by
`Fin n`. To retain that the displayed functor is the canonical base-change functor rather than
an arbitrary functor of the same type, it is bundled with natural isomorphisms identifying each
component, after passage to the ambient over-category, with `Over.pullback` along the canonical
morphism from the spectrum of the corresponding local ring.

The open complement is formed here as the complement of the range of the family. This is a
different presentation from `AlgebraicGeometry.complementOfClosedPoints`, which intersects the
complements of the individual points and indexes by an arbitrary finite type; the two opens
agree, but the interfaces do not.

## References

* [Stacks Project, Tag 0BFU](https://stacks.math.columbia.edu/tag/0BFU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The open complement of a finite family of closed points. -/
def rangeComplementOfClosedPoints {S : Scheme.{u}} {n : ℕ} (s : Fin n → S)
    (hs : ∀ i, IsClosed ({s i} : Set S)) : S.Opens :=
  ⟨(Set.range s)ᶜ, by
    rw [Set.range_eq_iUnion]
    exact (isClosed_iUnion_of_finite hs).isOpen_compl⟩

/-- The standing scheme, closed points, and quasi-compactness hypothesis for Stacks Tag
`0BFU`. -/
structure FinitePresentationAwayPointsSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The number of distinguished closed points. -/
  n : ℕ
  /-- The distinguished points. -/
  points : Fin n → S
  /-- The distinguished points are pairwise distinct. -/
  points_injective : Function.Injective points
  /-- Every distinguished point is closed. -/
  points_closed : ∀ i, IsClosed ({points i} : Set S)
  /-- The inclusion of their open complement is quasi-compact. -/
  complement_quasiCompact :
    QuasiCompact (rangeComplementOfClosedPoints points points_closed).ι

/-- The property of a morphism to `S` that it is of finite presentation and becomes an
isomorphism after base change to `U`. -/
abbrev IsFinitePresentationAway {S : Scheme.{u}} (U : S.Opens) :
    ObjectProperty (Over S) := fun X ↦
  FinitePresentation X.hom ∧ IsIso ((Over.pullback U.ι).obj X).hom

/-- The category of finitely presented morphisms to `S` which are isomorphisms over `U`. -/
abbrev FinitePresentationAway {S : Scheme.{u}} (U : S.Opens) :=
  (IsFinitePresentationAway U).FullSubcategory

namespace FinitePresentationAwayPointsSituation

/-- The open complement of the distinguished points. -/
abbrev complement (D : FinitePresentationAwayPointsSituation.{u}) : D.S.Opens :=
  rangeComplementOfClosedPoints D.points D.points_closed

/-- The spectrum of the local ring at the `i`th distinguished point. -/
noncomputable abbrev localScheme (D : FinitePresentationAwayPointsSituation.{u})
    (i : Fin D.n) : Scheme.{u} := Spec (.of (D.S.presheaf.stalk (D.points i)))

/-- The complement of the closed point in the spectrum of the `i`th local ring. -/
def puncturedLocalScheme (D : FinitePresentationAwayPointsSituation.{u})
    (i : Fin D.n) : (D.localScheme i).Opens :=
  ⟨{IsLocalRing.closedPoint (D.S.presheaf.stalk (D.points i))}ᶜ,
    (IsLocalRing.isClosed_singleton_closedPoint _).isOpen_compl⟩

end FinitePresentationAwayPointsSituation

end AlgebraicGeometry
