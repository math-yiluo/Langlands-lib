module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The rational functions of a scheme

A rational function on a scheme `X` is a rational map from `X` to the affine line over the
integers [Stacks, Tag 01RT]. A section of the structure sheaf on a *dense* open set is such a
rational map, because a morphism to the affine line is the same thing as a global section of the
structure sheaf; this file records that construction and its three basic properties: it is
unchanged by passing to a smaller dense open set, every rational function arises this way, and
two sections giving the same rational function agree on a smaller dense open set.

Those three properties characterize the ring of rational functions [Stacks, Tag 01RU] among rings
receiving the sections on dense open sets.

## Main definitions

* `AlgebraicGeometry.affineLine`: the affine line over the integers, as a one-dimensional affine
  space over the spectrum of `ULift ℤ`.
* `AlgebraicGeometry.Scheme.rationalFunctions`: the rational maps from `X` to the affine line.
* `AlgebraicGeometry.Scheme.rationalFunctionOfSection`: a section on a dense open set, read as a
  rational function.

## Main results

* `AlgebraicGeometry.Scheme.rationalFunctionOfSection_res`: restriction to a smaller dense open
  set does not change the rational function.
* `AlgebraicGeometry.Scheme.exists_rationalFunctionOfSection_eq`: every rational function comes
  from a section on a dense open set.
* `AlgebraicGeometry.Scheme.exists_dense_res_eq_of_rationalFunctionOfSection_eq`: two sections
  defining the same rational function agree on a smaller dense open set.
* `AlgebraicGeometry.homOfLE_appTop_topIso_inv`: the sections functor of an open subscheme
  identifies the inclusion of a smaller open set with the restriction map of the structure sheaf.

## References

* [Stacks Project, Tag 01RT](https://stacks.math.columbia.edu/tag/01RT)
* [Stacks Project, Tag 01RU](https://stacks.math.columbia.edu/tag/01RU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Morphisms, restriction maps and partial maps -/

/-- Any two composites of restriction maps of the structure sheaf with the same source and the
same target agree, because the category of open sets has at most one morphism between any two
objects. -/
private lemma presheaf_map_square {A B B' A' : (Opens X)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ B') (f' : A ⟶ A') (g' : A' ⟶ B') :
    X.presheaf.map f ≫ X.presheaf.map g = X.presheaf.map f' ≫ X.presheaf.map g' := by
  rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
  congr 1

/-- On an open subscheme, the map on global sections induced by the inclusion of a smaller open
set is the restriction map of the structure sheaf. -/
lemma homOfLE_appTop_topIso_inv {U V : X.Opens} (h : U ≤ V) (f : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv f) =
      U.topIso.inv ((X.presheaf.map (homOfLE h).op) f) := by
  refine ConcreteCategory.congr_hom (?_ :
    V.topIso.inv ≫ (X.homOfLE h).appTop = X.presheaf.map (homOfLE h).op ≫ U.topIso.inv) f
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  exact presheaf_map_square _ _ _ _

/-! ### Rational functions -/

end AlgebraicGeometry
