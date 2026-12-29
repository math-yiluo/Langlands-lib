# Fixed restriction and the twist part of an alignment

Let $f=r\mathbin{;}v$ be the composite from the simply connected torus
to the image torus and $j$ the inclusion of the connected fixed torus on
the simply connected side. `fixedRestriction` maps the first cohomology
of the dual complex to points of the dual fixed torus. It pairs with the
[fixed vertex](FixedVertex.md), so on a cycle $(a,b)$ its value is
$\widehat j(b)$.

## Exactness and adjustment

`push_fixed_iff` proves that the cocharacters annihilated by $f$ are
precisely those coming from $j$. Indeed, the [image formula](PairTateAmbient.md)
identifies the composite with the image inclusion with $1-\theta$ after
applying $r$. Injectivity on cocharacters and compatibility with the twist
then give a fixed cocharacter on the simply connected side, which
[factors through the connected fixed torus](EndoscopicRootsNorm.md).
The converse is `push_fixed`. Passing to the quotient by the kernel and
extending characters into $\mathbb C^\times$ gives exactness on dual points
in `pull_fixed_iff`.

Thus two full torus points $d,d'$ have the same restriction along $j$
followed by $r$ exactly when there is a full torus point $t$ such that
$t d\hat\theta(t)^{-1}$ and $d'$ agree on the simply connected side.
`fixed_change_iff` obtains $t$ by lifting a point of the dual image torus
and using [the dual difference formula](MarkedComplex.md).

## The alignment criterion

Under the ambient marking, transport, common projection and embedding
hypotheses of [the marked class](MarkedClass.md), for a Baire topological
Weil group, `fixedRestriction_eq_iff_twist` compares this class with a
cycle $z$ with full lift $M$. Their fixed restrictions agree if and only
if some aligning conjugation takes the source twist to the target twist
translated by $M.d$, up to a central factor. The forward direction applies
`fixed_change_iff` to a twist difference and $M.d$, then multiplies the
alignment on the left by the matrix of $t$. The converse uses the same
[vertex comparison](MarkedRealization.md) at the given alignment. The
condition on the Weil lifts remains a separate part of realization.
