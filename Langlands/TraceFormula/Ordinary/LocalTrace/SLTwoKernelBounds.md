# Absolute integrability on the central quotient

`SLTwo.integrable_kernel_and_diagonal` proves the two integrability conclusions
of `SLTwoLocalTruncationStatement` for continuous tests with the given common
central character, assuming compact support only for the first test. The field
is locally compact, nontrivially normed and ultrametric. The result holds for
every pair of kernel arguments and every real cutoff. It requires no torus
measure or asymptotic hypothesis.

The proof derives these properties from the pushforward convention in
`SLTwoGroupKernel`. For a normal subgroup $Z$ of a measurable group $H$,
`integrable_onQuotient_map_iff` pulls a measurable $Z$-invariant function on
$H$ down to $H/Z$ and compares integrability using `integrable_map_measure`.
The lifted function is the original function by `onQuotient_mk`.

If $Z$ is central, the character factors in
$f_1(xu)\overline{f_2(uy)}$ cancel under translation of $u$ by $Z$.
The first factor has compact support in $u$ since left translation is a
homeomorphism. Continuity and finiteness of the group measure on compact sets
therefore give integrability on the quotient.

For an invariant measurable cutoff $u$, `diagonalDensity` is
\[
 y\longmapsto\int_H f_1(x)\overline{f_2(y^{-1}xy)}u(y)\,d\mu(x).
\]
For a σ-finite left invariant measure, `kernel_diagonal_map` identifies it
with the diagonal kernel times $u$. It is measurable by integration in $x$
and invariant in $y$ by centrality. Joint integrability on $H\times H$
gives integrability of this density by Fubini and hence of its descent.
For $\mathrm{SL}_2$ with the Cartan cutoff, `integrable_groupDensity`
supplies joint integrability and `truncation_center` gives invariance.
