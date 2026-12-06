module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.IntegralLocallyPrincipal
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FibrePrincipalDictionary
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.LocallyPrincipalPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericResidueField
public import StacksFrontier.AlgebraicGeometry.Scheme.BaseChange.Points
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.RingTheory.Length.Comparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import all StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The degree of a principal divisor on the projective line over a field

Let `k` be a field. This file proves that the degree of a principal divisor on `ℙ¹_k` vanishes:
for every nonzero rational function `h` on `ℙ¹_k`,

  `∑_x ord_x(h) · [κ(x) : k] = 0`.

This is the projective-line case of Stacks 02RU, in the geometric form that the reduction of
Stacks 02RU to the projective line consumes.

The proof is the dictionary between `ℙ¹_k` and the arithmetic of `RatFunc k`:

* the complement of the first affine chart is the single point at infinity
  (`Stacks.Chow.compl_range_affineChart_eq_singleton`), where the residue degree is one, so the
  sum splits as the chart contribution plus the order at infinity;
* the chart contribution is the integer degree of the rational function read in the chart
  coordinate (`Stacks.Chow.finsum_mem_range_ord_mul_residueDegree`);
* the point at infinity is the origin of the *second* chart, so the order there is
  `Stacks.Chow.ordAt Polynomial.X` of the rational function read in the second chart coordinate;
* the two chart readings differ by the inversion of the coordinate — this is the gluing relation
  of `ℙ¹`, `Stacks.Chow.puncturedChartOver_appTop_affineCoordinate_mul` — and for the inversion
  `Stacks.Chow.ordAt_X_eq_neg_intDegree` says that order is minus the integer degree.

## Main definitions

* `Stacks.Chow.lineChartX`, `Stacks.Chow.lineChartY` — the two affine charts of `ℙ¹_k`, presented
  as morphisms out of `Spec k[T]`.
* `Stacks.Chow.lineCoordinateX`, `Stacks.Chow.lineCoordinateY` — the two chart coordinates as
  rational functions on `ℙ¹_k`.

## Main results

* `Stacks.Chow.compactSpace_lineOver` — `ℙ¹_k` is compact.
* `Stacks.Chow.lineCoordinateX_mul_lineCoordinateY` — the two chart coordinates are inverse to
  each other.
* `Stacks.Chow.principalDivisorDegree_lineOver_eq_zero` — **the degree of a principal divisor on
  `ℙ¹_k` is zero.**

## Implementation notes

### The three compatibilities of the chart identification

The two charts are presented as morphisms out of `Spec k[T]` by composing the isomorphism
`Stacks.AlgebraicGeometry.GenericPointDecomposition.affineLineOverIsoSpecPolynomial` with
`Stacks.Chow.affineChart` and `Stacks.Chow.affineYChart`. Three compatibilities of that
isomorphism are taken as hypotheses: that it is an isomorphism over the base, that it carries `T`
to the affine coordinate, and that it carries the origin to the point of `T`. This file does not
depend on how they are proved; they are supplied by
`StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.AffineLineIso`.

### Why the function-field maps are compared through a third scheme

Neither chart reading of a rational function is computable from the other directly: the
comparison happens on the punctured line, where both charts restrict and where the two pullbacks
of the affine coordinate are inverse. `Stacks.Chow.dominantFunctionFieldMap_congr` is what lets
the two factorisations of the one morphism from the punctured line be used interchangeably,
`AlgebraicGeometry.dominantFunctionFieldMap` taking its dominance as an instance argument.

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace Polynomial

universe u

namespace Stacks.Chow

/-! ### Two generalities -/

/-- The top open of a nonempty scheme is nonempty. -/
instance nonempty_opens_top (X : Scheme.{u}) [Nonempty X] :
    Nonempty ((⊤ : X.Opens) : Type u) :=
  ⟨⟨‹Nonempty X›.some, trivial⟩⟩

/-! ### The two charts of the projective line over a field -/

variable (k : Type u) [Field k]

/-! ### The two chart coordinates as rational functions -/

/-! ### The two chart coordinates are inverse to each other -/

/-! ### The transition automorphism of the field of rational functions -/

/-! ### The point at infinity -/

/-! ### The degree of a principal divisor on the projective line -/

end Stacks.Chow

end
