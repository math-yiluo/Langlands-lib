# Descent of twisted heights and comparison with Arthur

`Langlands.TraceFormula.TwistedParabolic.cutoffStatement` proves
[CutoffStatement](CutoffStatement.md) for the orbit coordinates of
[Cutoff](Cutoff.md). The descent argument works for any permutation of the
simple roots and every truncation parameter.

## Rational representatives

Write $\Delta$ for the simple roots, $I$ for a subset of their orbits and
$J=\texttt{roots}\,\sigma\,I$ for the union of the orbits in $I$.
`bijective_restrictToTorus_empty` applied to `parabolicSpacesComparison`
gives the bijection used to read the minimal height $H_0$ in the real
cocharacter space.

For $c=P_J(F)r$ let $s$ be the representative `c.out`. The right coset
relation gives $sr^{-1}\in P_J(F)$. Applying `height_sub_mem_span` from
[ArthurTruncationCutoffCovariance](../../Global/ArthurTruncationCutoffCovariance.md)
to $sr^{-1}$ and $rx$ places
$$
H_0(sx)-H_0(rx) \in \operatorname{span}_{\mathbb R}\{a^\vee : a\in J\}.
$$
Each orbit outside $I$ consists of roots outside $J$. By
`fullWeight_eq_zero_of_mem_corootSpan`, every fundamental weight in its
average vanishes on this span. Thus `project_eq_zero_of_mem_corootSpan`
gives zero in every coordinate. Linearity then gives `projectedHeight_mk`,
the equality of the projections of $H_0(sx)-p$ and $H_0(rx)-p$. Applying
`strict` to this equality proves descent of the cutoff, including on walls.

## Identity permutation

`Equiv.Perm.sameCycle_one` makes the orbit map injective, so the chosen
representative of the orbit of $a$ is $a$ itself. `exists_indexEquiv_one`
sends $I$ to the finite set of roots in its orbits. The inverse selects
orbits whose representatives belong to the given finite set. The orbit
map also bijects $\Delta\setminus J$ with the complement of $I$.
`exponent_one` counts this difference, giving $|\Delta|-|J|$ as the
exponent in [Arthur's truncation](../../Global/ArthurTruncation.md).

`orbitWeight_one` computes the normalized sum over the singleton $\{a\}$
as the full fundamental weight at $a$. Therefore the positivity tests for
orbits outside $I$ agree in both directions with the strict tests for
roots in $\Delta\setminus J$ in `ArthurRelative.tauHat_eq`. This proves
`tauHat_one` for every vector, including the case $J=\Delta$ where both
tests are vacuous.
