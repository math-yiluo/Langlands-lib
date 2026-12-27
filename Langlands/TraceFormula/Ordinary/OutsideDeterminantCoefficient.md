# Recovering the outside coefficient at all base points

The normalizing factors of Arthur, *A stable trace formula I. General
expansions*, §3, pp. 42–45, are initially compared at generic unitary
parameters. `OutsideSplitting.genericCoefficient` implements the extension
needed to recover a continuous coefficient from these comparisons. First take
the chamber limit off the walls at a variable base parameter. Then take its
limit at the given point along the intersection of the neighborhood filter
and the residual filter. This second limit uses no choice of regular set.
The definition uses `limUnder` and asserts no convergence for arbitrary input.

`genericCoefficient_eq` proves uniqueness and identifies this extension if
the chamber sums converge to a continuous function on a residual set. In a
Baire space each residual set is dense, so the intersected filter is nontrivial.
The inner limit agrees with the given function eventually along this filter,
and continuity determines the outer limit.

`Chamber.regular_weights` applies this principle on the quotient in Riesz
coordinates. A positive multiple of a restricted root of the reference chamber
is nonzero. Each active weight lies in the quotient subspace, and pairing
with it is a surjective open linear map to the real line. Hence the inverse
image of its open dense regular domain is open dense. The finitely many
regularity conditions hold simultaneously on a residual set.

`Satake.determinantCoefficient` applies the construction to the family of
ordered determinants. Under the hypotheses of `Satake.determinant_limit`
with the partial products supplied by `FiniteOrder`, `determinantCoefficient_eq`
identifies it everywhere with `Satake.distinct`. The analytic estimate for
that coefficient supplies continuity for the identification and then yields
`determinantCoefficient_estimate`, including polynomially weighted absolute
integrability. This identification retains the subgroup and twist hypotheses
as well as unitarity and compatibility with opposite factors.
