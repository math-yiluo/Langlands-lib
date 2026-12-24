# Splitting on outside fixed vectors

Arthur, *A Stable Trace Formula I*, §3, p. 48, splits the product of the
outside scalar family with the normalized operator family. This module
derives the corresponding comparison of weights on sections, conditional
on the chamber limits and the identification of the Levi spaces.

Fix an inducing Levi $M\le N$, a spherical label $\sigma$ and a relative
twist $\eta$. `projectedRatio` evaluates the outside $r$-coefficient on
the orthogonal projection of the full parameter to the relative space
for each intermediate Levi $K$. Under `HeightPairing`,
`projectedRatio_eq` identifies this parameter with that of the twist
restricted to $M\le K$.

`ChamberData` specifies a scalar family with these face limits and an
operator family on the selected representation. For every vector $y$
fixed by the outside compact and every test vector $z$, it requires that
the normalized matrix coefficient against $z$ is a family, that its
product with the scalar family has weighted limit given by the global
weight on $y$, and that its prime limits grouped by $K$ give the matrix
coefficient of the local weight $U_K$ on $y$.

Assume the height pairing and a bijection $K\mapsto\mathfrak a_K$ between
the Levi interval $[M,N]$ and the Levi spaces of the root model.
`ChamberData.split` then gives
$$
\sum_{M\le K\le N} r_M^K(\sigma,\eta|_{M,K})\,U_K y
= J_M y,
$$
where $J_M$ denotes the global weight. The proof tests against $z$,
applies `ChamberSplitting.product`, discards zero terms outside the
interval and reindexes by the bijection. Nondegeneracy of the inner
product gives the vector equality. `agreeOnFixed_of_chambers` applies
this argument almost everywhere in the twist for each label. The
existence of such chamber data is a separate analytic input.
