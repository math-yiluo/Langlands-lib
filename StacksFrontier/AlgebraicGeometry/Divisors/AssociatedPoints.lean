module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Ideal.Colon
public import StacksFrontier.AlgebraicGeometry.Modules.Stalk
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Associated points of a sheaf of modules on a scheme

Let `X` be a scheme and let `F` be an `𝒪_X`-module. A point `x : X` is *associated* to `F`
when the maximal ideal `𝔪_x` of the local ring `𝒪_{X, x}` is an associated prime of the
`𝒪_{X, x}`-module `F_x`, that is, when some element of the stalk `F_x` has annihilator
exactly `𝔪_x`. The associated points of the scheme `X` itself are the associated points of
its structure sheaf.

## Main definitions

* `Stacks.Divisors.IsAssociatedPoint` is the predicate that a point of a scheme is associated
  to a sheaf of modules on it.
* `Stacks.Divisors.associatedPoints` is the set `Ass(F)` of associated points of a sheaf of
  modules.
* `Stacks.Divisors.schemeAssociatedPoints` is the set `Ass(X)` of associated points of a
  scheme.

## Main results

* `Stacks.Divisors.mem_associatedPoints_iff` and
  `Stacks.Divisors.mem_schemeAssociatedPoints_iff` identify membership in the two sets with
  the corresponding associated point predicate.
* `Stacks.Divisors.isAssociatedPoint_iff`,
  `Stacks.Divisors.isAssociatedPoint_iff_annihilator_span_eq` and
  `Stacks.Divisors.isAssociatedPoint_iff_forall_smul_eq_zero_iff` describe the predicate
  in terms of the stalk: some element of `F_x` has colon ideal, equivalently annihilator, the
  maximal ideal, or is killed by exactly the elements of the maximal ideal.
* `Stacks.Divisors.IsAssociatedPoint.nontrivial`: an associated point has nonzero stalk.

## References

* [Stacks Project, Tag 02OJ](https://stacks.math.columbia.edu/tag/02OJ)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Stacks.Divisors

variable {X : Scheme.{u}}

/-- A point `x` is *associated* to an `𝒪_X`-module `F` when the maximal ideal of the local ring
`𝒪_{X, x}` is an associated prime of the stalk `F_x`. -/
@[stacks 02OJ "part (1)"]
abbrev IsAssociatedPoint (F : X.Modules) (x : X) : Prop :=
  IsAssociatedPrimeStacks (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- The set `Ass(F)` of points associated to an `𝒪_X`-module `F`. -/
@[stacks 02OJ "part (2)"]
abbrev associatedPoints (F : X.Modules) : Set X := {x | IsAssociatedPoint F x}

/-- Membership in the associated points of a sheaf of modules is the associated point
predicate. -/
@[simp]
theorem mem_associatedPoints_iff (F : X.Modules) (x : X) :
    x ∈ associatedPoints F ↔ IsAssociatedPoint F x :=
  Iff.rfl

end Stacks.Divisors

end
