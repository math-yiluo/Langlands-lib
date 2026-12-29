# The norm-one Levi boundary after relative truncation

`TruncatedBoundaryStatement` is a consequence of the Levi slice identity,
rapid decay on Siegel sets and reduction theory. It supplies a common
$L^2$ space for the truncated sections used in discrete spectral estimates.
Before truncation, automorphy on a parabolic quotient alone gives no such
bound in this argument.

Let $F$ be a number field. Fix a standard parabolic family for a connected
reductive $G/F$, an index $J$ with Levi $M$, and relative root reflection
data. Assume a maximal compact $K$ giving Iwasawa decompositions at the
minimal parabolic and at $P_J$. Assume that restriction to the chosen torus
at the minimal parabolic is bijective. Fix a closed matrix embedding of $G$
and smooth structure as in `IsAutomorphicOn`.

There exists a real threshold $c$ such that, for any finite enumeration
`SR` of the set $J$ and any $T$ satisfying $\beta(T)>c$ for every
$\beta\in J$, the following holds for every automorphic function $\varphi$
on the $P_J$ quotient with the indicated embedding and archimedean compact.
Write $j$ for the adelic Levi inclusion and $\psi=\Lambda^{T,P_J}\varphi$
for `ArthurTruncation.relativeTruncation`. Then

$$
  R(m,k)=\psi(j(m)k),\qquad (m,k)\in M(\mathbb A_F)^1\times K,
$$

is measurable and bounded on the whole product. The bound can depend on
$T$ and $\varphi$. The function belongs to $L^2$ for the product of Haar
measure restricted to the chosen left fundamental domain for $M(F)$ and
Haar probability on $K$. If `fam.IsCuspidalAlong J φ` holds, meaning that
all the constant terms at indices strictly below $J$ vanish, then
$\psi=\varphi$ on all of $G(\mathbb A_F)$.

The threshold only concerns the simple roots of the Levi because relative
truncation on a Levi slice agrees with full truncation for $M$. The decay
estimate at exponent zero gives boundedness on a norm-one Siegel set.
Rational invariance extends the bound to the whole norm-one group. Finite
volume then suffices for square integrability. In the cuspidal case the
only surviving term in the relative truncation sum is the term at $J$.
