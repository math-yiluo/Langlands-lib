# A regular cocharacter in the neutral fixed group

Write $H$ for the identity component of the fixed group of the chart
automorphism. The geometric pinning supplies an invariant Borel pair
at $1$, so `neutralReductive` gives connected reductivity of $H$.

`pinnedCorootDescent` gives a ground-field cocharacter $\chi$ in the
ambient group whose geometric extension is the positive coroot sum
of the pinning. This sum is fixed by the pinned automorphism. The
equality descends by injectivity of base change on cocharacters.
Consequently $\chi$ factors through the full fixed group and, since
the multiplicative group is connected, through $H$. Denote the
resulting cocharacter of $H$ by $w$.

The centralizer $Z$ of $w$ is connected reductive by
`dynamicCentralizerReductive`. After extension to an algebraic closure,
its inclusion in the ambient group factors through the centralizer
of $\chi$. Regularity of the positive coroot sum identifies this
centralizer with the pinned torus. Thus the geometric group $Z$ embeds
in a commutative group and is solvable. Being connected reductive, it
is a torus. This proves the torus property over the ground field.

Finally `IsSplitTorus.isQuasiSplit_of_torusCentralizer` applied to $w$
gives quasi-splitness of $H$.
