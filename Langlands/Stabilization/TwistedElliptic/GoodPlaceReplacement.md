# Separating and replacing one finite coordinate

This module supplies the factorization, support and smoothness arguments for
`GoodPlaceAwayFactorStatement`. The factorization is internal to the adelic
point model. It requires no integral model or choice of a local measure.

For a finite place $v$ let $p$ be evaluation and $j$ the inclusion supported
at $v$. Write $k(x)=j(p(x))$ for `keep` and $e(x)=xk(x)^{-1}$ for `erase`.
Both are continuous homomorphisms. To check multiplicativity of $e$,
compare all place projections. At $v$ the result is the identity and at
each other place it is the original projection. Thus $e$ and $k$ are
idempotent, kill each other's images, and satisfy $e(x)k(x)=x$.

## Uniform factorization

Let $f$ be an adelic test with $f(1)=1$. Take a finite right stabilizer
level $J$ from its smoothness and pull it back along the finite projection
to get a neighborhood of the identity. The coordinate hull of
$\{1\}\cup\operatorname{tsupp}(f)$ is compact by `isCompact_coordinateHull`.
The estimate `eventually_away_mem_nhds` from `ProjectionEventualSlice`
applied to this hull and neighborhood gives a finite exceptional set.
For every other finite place and every $x$ with $f(x)\ne 0$, the point
$k(x)$ is in the hull and is trivial throughout the exceptional set.
Its finite projection lies in $J$ and its infinite projection is trivial.
Consequently $f(yk(x))=f(y)$ for every $y$.

If $f(k(x))=0$, the last equality at $y=1$ forces $f(x)=0$.
Otherwise apply the same argument to $k(x)$ and use idempotence.
Evaluating at $1$ and at $e(x)$ proves `eventually_factor`, namely

$$f(k(x))\in\{0,1\},\qquad f(x)=f(e(x))f(k(x)).$$

## Replacing the local factor

For a continuous multiplicative equivalence $i:L\to A(F_v)$ put
$q=i^{-1}p$. If $b$ is supported in a compact set $S$ of $L$, the support
of $g(x)=f(e(x))b(q(x))$ lies in the compact product
$\operatorname{tsupp}(f)\,j(i(S))$, by the factorization of $x$ itself.
This proves `replacement_compact` at every finite place.

For the indicator of a compact open subgroup $K$, continuity follows
from clopenness. Decompose the adelic pair with infinite component $a$
and finite component $c$ as the product of their inclusions. Erasure fixes
the infinite inclusion and preserves the subgroup of finite points, while
$q$ kills the infinite inclusion. Each infinite slice of $g$ is therefore
a scalar multiple of the corresponding slice of $f$ at the erased finite
component. The plot-smooth functions form a submodule. For each of the
left and right stabilizer levels of $f$, pull it back along finite inclusion,
erasure and finite projection. Intersect the result with the preimage of
$K$ under finite inclusion followed by $q$. These open subgroups fix $g$
on the respective sides by cancellation in $K$. This proves `replacement_test`.
