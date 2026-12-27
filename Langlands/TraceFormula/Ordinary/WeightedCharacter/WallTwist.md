# Twisting an integral intertwiner across a rank-one wall

Let $G$ be a connected reductive group over a nonarchimedean local field,
$H$ the parameter Levi of a cocharacter, and $x,y$ two gallery vertices
with common Levi $H$. Fix a split component of $H$, a compact open
subgroup of $G(F)$ and a `DynamicRankOneWall` between the two vertices.
Write $L$ for the wall Levi, $i:H\to L$ for its inner Levi inclusion and
$j:L\to G$ for the outer inclusion.

`WallTwistStatement` gives a `TransverseAxis` for $i$. Its coordinate is
$t(w)=\Im w(k)$, where $k$ generates the kernel on valuation images. At
any unitary unramified base point, the twists by $w,w'$ with $t(w)=t(w')$
differ by the restriction of a unitary unramified character of $L(F)$.

## Operator identity

For every such character $\eta$ of $L(F)$ take $\nu=\eta\circ i$. Let
$\sigma$ be any smooth complex representation of $H(F)$ and put
$\sigma'=\sigma\otimes\nu$. Suppose both representations are
`representedIsPQRegular` in the direction $x\to y$. Let $J,J'$ denote
the two `galleryIntegralOperator` maps for this direction with the same
`galleryPairHaar`.

The predicate `Wall.Covariant` says that for any fixed $g\in G(F)$,
sections $s,s'$ in the two represented inductions at $x$ satisfying
$$
s'(j(m)g)=\eta(m)s(j(m)g)\qquad(m\in L(F))
$$
satisfy the same identity at $y$ after applying the operators,
$$
(J's')(j(m)g)=\eta(m)(Js)(j(m)g)\qquad(m\in L(F)).
$$
In particular the values at $g$ agree. The input condition is imposed on
just one right translate of $j(L(F))$. If both reverse regularity
conditions hold as well, any scalar for the represented round trip
$x\to y\to x$ at $\sigma$ is a scalar for the round trip at $\sigma'$.

This statement is derived from the valuation kernel coordinates of a
maximal Levi, the induction in stages formula for integral intertwiners
and the character multiplication equivalences for the inner parabolics.
It refines the scalar comparison in `DynamicRankOneWallTwist` by
retaining the action of the individual operator on sections. No
continuation to singular parameters is asserted here.
