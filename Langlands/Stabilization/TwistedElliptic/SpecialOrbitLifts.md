# Small representatives in the inner form of the enlargement

`Enlargement.OrbitLift.small` supplies the local lifting argument used in
[SpecialOrbitCharacterProof](SpecialOrbitCharacterProof.md). The group
$H$ and the enlarged maximal torus $T_1$ are those of the connected
enlargement in J.-P. Labesse, *Stable twisted trace formula: elliptic
terms* (2004), §IV.2, pp. 513–514. This is a derived geometric lemma.
It adapts the pair construction in [InnerPairs](InnerPairs.md) and the
descent argument in [InnerSmallNearOneProof](InnerSmallNearOneProof.md)
to the inner isomorphism $Y.e$ of the enlargement.

Write $B=Y.B$, $C=R.CG$, $\pi=P.\mathrm{ambientCover}$ and
$t=P.t$. The cochain $U$ in $C(\bar F)$ may be any lift of the original
twisting cochain $u$ modulo the centre. Given a neighbourhood $W$ of
$1$ in $T_1(\mathbb A)$, every $g$ sufficiently close to $1$ in
$B(\mathbb A)$ has a factorization over the geometric adeles

$$
 Y.\mathrm{wide}(g)=\pi(X)t(s),\qquad s\in W,
 \qquad X\,{}^{t(s)}U_\sigma=U_\sigma\sigma(X).
$$

Here the superscript denotes the lifted conjugation on $C$. The last
identity holds for every $\sigma$, with the same $X$ and $s$.

## The descent datum

`coverH` applies `AdelicPair.ambient_derivedCover` to `P.toAdelicPair`.
Thus $C$ still covers the derived group of $H$. On an arbitrary test
scheme an element of $H$ lifts locally to $C$ up to the centre. Conjugation
by such a lift is independent of the lift, so fppf descent gives the
operation `conj`. Its pullback, product and projection laws follow by
checking them on a common cover. On geometric adeles `conj_wide`
identifies this operation with the relation `EnlConj`.

Over $\bar F$ use the product $C\times T_1$ with the change of coordinates

$$
 (X,s)\longmapsto
 \left(U_\sigma^{-1}X\,{}^{t(s)}U_\sigma,s\right)
$$

above the action of $\sigma$ on the coefficient field. The action law
`twist_mul` uses the centrality of the defect of $U$. Central elements
act trivially in the displayed change of coordinates. Local constancy
comes from that of $U$. Since $j$ carries central sections to central
sections, `twist_product` gives conjugation by $j(u_\sigma)^{-1}$ on
$\pi(X)t(s)$. The same law for the inner isomorphism, obtained from
`HasseChart.galConj_eq` with the identity map, shows that projection to
$B$ through its inverse is invariant. Both the unit section and projection
to $T_1$ are compatible with descent.

## Lifting near the identity

`original_properties` verifies smoothness, surjectivity and geometric
connectedness of the projection after extension of scalars. These follow
from the derived cover times maximal torus product and the torus preimage
of $T_1$ in $C$. Composition with the inverse inner isomorphism preserves
these properties. `InnerDescent.lift_near_one` now supplies an equivariant
geometric adelic pair with prescribed projection $g$ and torus coordinate
in $W$. Reading its two projections and the equivariance of its covering
coordinate gives the claimed equations.
