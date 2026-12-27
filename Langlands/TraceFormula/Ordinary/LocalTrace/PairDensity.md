# Continuity of paired densities

This is an internal criterion for `ContinuousDensity` in `SchwartzPassage`.
Let $E$ be a complex vector space with a topology making addition and
negation continuous. Let $\Phi$ be a complex linear map from $E$ to
complex functions on a measure space $(X,\mu)$. Assume each $\Phi f$ is
a.e. strongly measurable, each $\Phi f\,\overline{\Phi f}$ is integrable,
and
\[
 f\longmapsto\int_X \Phi f(x)\overline{\Phi f(x)}\,d\mu(x)
\]
is continuous at zero. Then `ContinuousDensity.of_pair` gives a jointly
continuous realization of $(f,g)\mapsto\Phi f\,\overline{\Phi g}$ in
$L^1(X,\mu)$. This criterion applies to a character expansion when the
self-pairing can be estimated on the geometric side.

The real part of the self-product is the squared norm, giving `pair_memLp`.
`pairL2` takes the almost-everywhere class of each function in $L^2$.
`pairL2_inner` recovers the integrated product as the inner product with
$g$ in the conjugate-linear slot. The norm of `pairL2` at $f$ is the
square root of the real part of the displayed integral. Continuity at
zero therefore suffices for continuity of this linear map everywhere.
Finally the continuous real bilinear map $(z,w)\mapsto z\overline w$
induces a continuous product $L^2\times L^2\to L^1$ by Hölder's inequality.
The proof verifies almost-everywhere agreement with the stated functions
for each pair of tests.
