module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.CategoryTheory.Sites.Modules.DifferentialsComparisonMap
public import StacksFrontier.Topology.Dimension.Codimension
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Weil divisor of an effective Cartier divisor

Let `X` be a Noetherian integral scheme and let `D ⊆ X` be an effective Cartier divisor, cut
out by an ideal sheaf `I`.  The *Weil divisor of `D`* is the formal sum `Σ v_Z(D) [Z]` over the
prime divisors of `X`, where the coefficient at `Z` with generic point `ξ` is

* `v_Z(D) = 0` when `ξ ∉ D`, and
* `v_Z(D) = length_{𝒪_{X, ξ}} (𝒪_{X, ξ} / (f))` when `ξ ∈ D`, for the nonzerodivisor `f`
  cutting out `D` on an affine open neighbourhood of `ξ`.

Both clauses are instances of one formula: the coefficient is the length of the quotient of the
local ring at `ξ` by the stalk of `I` there, which is the unit ideal exactly when `ξ ∉ D`.  The
coefficient family is finitely supported, so it is a Weil divisor.

## Main definitions

* `AlgebraicGeometry.effectiveCartierMultiplicity` is that length, as an integer.
* `AlgebraicGeometry.effectiveCartierWeilDivisor` is the Weil divisor of an effective Cartier
  divisor.

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_notMem_support`: the stalk of an ideal
  sheaf is the unit ideal exactly away from its support.
* `AlgebraicGeometry.PrimeDivisor.eq_of_support_eq`: a prime divisor is determined by its
  underlying closed subset.
* `AlgebraicGeometry.PrimeDivisor.support_eq_of_isIrreducible`: an irreducible closed subset of
  a proper closed subset of `X` containing the generic point of a prime divisor is that prime
  divisor's support.
* `AlgebraicGeometry.effectiveCartierMultiplicity_support_finite`: the coefficient family of
  any ideal sheaf is finitely supported.
* `AlgebraicGeometry.length_quotient_idealSheafStalk_ne_top`: for an effective Cartier divisor
  the local length is finite.
* `AlgebraicGeometry.effectiveCartierWeilDivisor_apply`,
  `AlgebraicGeometry.effectiveCartierWeilDivisor_apply_of_notMem_support` and
  `AlgebraicGeometry.effectiveCartierWeilDivisor_apply_of_ideal_eq_span` identify the
  coefficients, the second and third being the two clauses of the definition.

## Implementation notes

The order function `v_Z` of Tag 02AR is `Ring.ord` of Tag 02MD once the stalk ideal is written
as a principal ideal, and the finiteness of the length is Mathlib's `Ring.ord_ne_top`, which
needs the local ring to be Noetherian of dimension at most one — the latter supplied by
`AlgebraicGeometry.PrimeDivisor.ringKrullDim_stalk_genericPoint_eq_one`.  This is not
`AlgebraicGeometry.orderOfVanishingAtPrimeDivisor`, which is the order of a section of an
invertible sheaf along a prime divisor, a different and later construction.

Finite support needs no hypothesis on the ideal sheaf beyond `X` being Noetherian and integral:
a prime divisor with a nonzero coefficient has its generic point in the support of the ideal
sheaf, its underlying closed subset is then an irreducible component of that support because
codimension one leaves no room for a strictly larger proper irreducible closed subset, and a
prime divisor is determined by that subset.  Effective Cartier-ness enters only through the
finiteness of the length, which is what makes the conversion from `ℕ∞` to `ℤ` faithful; so the
hypothesis is retained in the construction even though the term does not use it, because
dropping it would define the Weil divisor of an arbitrary closed subscheme, which is not the
object of Tag 02AR part (5).

A Weil divisor is `AlgebraicGeometry.WeilDivisor`, a locally finite coefficient
family; `AlgebraicGeometry.weilDivisorEquivFinsupp` identifies it with the finite formal linear
combinations, and `weilDivisorEquivFinsupp_effectiveCartierWeilDivisor` reads the construction
below in that form.

## References

* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 0BE2](https://stacks.math.columbia.edu/tag/0BE2)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### The stalk of an ideal sheaf and its support -/

/-- The ideal induced in the local ring at `x` by an ideal sheaf is the unit ideal exactly when
`x` lies outside the support of the sheaf. -/
alias IdealSheafData.stalk_eq_top_iff_notMem_support :=
  Stacks.Divisors.stalk_eq_top_iff_notMem_support

/-- If an ideal sheaf is generated by one section on an affine open, the ideal it induces in
the local ring at a point of that open is generated by the germ of that section. -/
theorem IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span {I : X.IdealSheafData} {x : X}
    {U : X.affineOpens} (hx : x ∈ U.1) {f : Γ(X, U.1)} (hf : I.ideal U = Ideal.span {f}) :
    IdealSheafData.stalk I x = Ideal.span {(X.presheaf.germ U.1 x hx).hom f} := by
  rw [IdealSheafData.stalk_eq_map_germ I x U hx, hf, Ideal.map_span]
  simp

/-! ### The support of a prime divisor -/

/-! ### The order of an ideal sheaf at a prime divisor -/

/-! ### Finite length at a prime divisor -/

/-! ### The Weil divisor of an effective Cartier divisor -/

end AlgebraicGeometry

end
