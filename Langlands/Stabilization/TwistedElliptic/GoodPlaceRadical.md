# Transferring vanishing by exchanging two local coordinates

The issue in `GoodPlaceAwayFactorStatement` is to retain the translated
radical vanishing of a fixed test after changing one finite component.
This module proves the transfer directly on two copies of the radical.
Write $e$ and $k$ for the erasure and retention homomorphisms of
`GoodPlaceReplacement` and $p$ for the projection at the chosen place.

## The subgroup and the exchange

A represented rational parabolic radical is the range of a composite
$U_0\to P_0\to A$ of closed subgroup embeddings. Affineness descends
along these closed immersions from the ambient affine group. On adelic
points, choose a preimage in $U_0$ and retain its single coordinate.
Naturality of evaluation (`atPlace_map`) shows that its image is the
retained coordinate of the given point. This proves `keep_radical`.

For any subgroup $N$ stable under $k$, the formula $e(n)=nk(n)^{-1}$
also preserves $N$. The map `exchange` on $N\times N$ sends

$$(n,n')\longmapsto (e(n)k(n'),e(n')k(n)).$$

It is continuous. Comparing both retained and erased parts gives
multiplicativity, and applying the map twice recovers the pair. For
locally compact second-countable $N$ in the finite-type setting, the
product Haar measure is preserved. Indeed the Haar character of this
continuous automorphism is one by involutivity, so the Haar change of
variables formula gives `exchange_preserves` for any Haar normalization.

## The integral identity

Suppose $N$ is also closed. Let $f$ be continuous and compactly supported,
with $f(1)=1$, $f(g)=f(e(g))f(k(g))$ and $f(k(g))\in\{0,1\}$. For any
complex function $b$ on the local group set $a(g)=f(e(g))b(p(g))$.
Fix $x,y$ and apply the exchange to the product
$a(xny)\,\lVert f(n')\rVert$. The result in `exchange_product` is

$$ f(e(x)n e(y))\,b(p(xn'y))\,\lVert f(e(n'))\rVert. $$

In fact the factor $f(k(n))$ survives taking its norm because it is
zero or one. It completes the first factor by the assumed factorization.
The product integral formula `integral_prod_mul` now gives

$$
 \left(\int_N a(xny)\,dn\right)\left(\int_N\lVert f(n')\rVert\,dn'\right)
 =\left(\int_N f(e(x)n e(y))\,dn\right)
  \left(\int_N b(p(xn'y))\lVert f(e(n'))\rVert\,dn'\right).
$$

This formula uses the total Bochner integral with its zero value for
nonintegrable functions. It asserts no integrability for arbitrary $b$.
The first factor on the right vanishes by the translated vanishing of $f$.
The norm integral on the left is strictly positive. Restriction to the
closed subgroup preserves compact support, and the continuous norm is
nonnegative and nonzero at the identity. Cancelling this integral in
$\mathbb C$ gives `replacement_vanishes`.
