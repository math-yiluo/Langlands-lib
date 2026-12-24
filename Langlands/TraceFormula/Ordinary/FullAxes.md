# Full and relative twist integrals

The integral before (3.15) in Arthur, *A Stable Trace Formula I*, §3,
p. 49, runs over twists of an intermediate Levi relative to the ambient
group. `SpectralOperators.proper` uses the full local axis at height
zero. This module gives a change of variables relating the two integrals.

For a height pairing `H` and local operators `W`, `FullAxes` specifies
a common central height space $z$ and measurable coordinates identifying
the full local twists of each Levi $K$ with
$\mathfrak a_K\cap z^\perp$. The coordinates must give the specified
character evaluations and carry the chosen measures to Euclidean volume.

For $K\le N$, `join` implements the orthogonal decomposition
$$
\mathfrak a_K\cap z^\perp =
(\mathfrak a_K\cap\mathfrak a_N^\perp)
\oplus(\mathfrak a_N\cap z^\perp).
$$
`twist_join` evaluates the character as the product of the relative
phase and the pullback of the full twist of $N$. By triviality of the
latter on the height subgroup of $N$, `on_relative` gives precisely the
relative twist on the relative domain. With `NormalizedAxes` for the
relative measures, `preserving` transports product measure to the full
twist measure by orthogonal addition.

For $K<N$, `fibre` integrates the weighted trace first over the full
twists of $N$. `integrable_fibre` and `proper_eq` use the integrability
in `SpectralOperators` and Fubini's theorem to obtain the weighted
character as the integral of this fibre over the relative twists. The
identification of the fibre with an operator trace on induced sections
requires a separate comparison.
