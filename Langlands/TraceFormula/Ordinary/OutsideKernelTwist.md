# Equality of compact pictures under twisting

Let $G=i(M)UK$ be an `IwasawaChart` of topological groups and $P=i(M)U$.
`projectLevi` is the continuous homomorphism from $P$ to $M$ obtained by
taking the first coordinate of `leviHomeomorph.symm`. Its product law
follows from `leviHomeomorph_mul`. The subgroup `compactLevi` is the
image of $P\cap K$ under this projection. It is compact since $P$ is
closed and $K$ is compact.

Suppose $w,z:M\to\mathbb C$ are continuous multiplicative functions
with value one at the identity, agreeing on `compactLevi`. For any finite
measure on $K$ and a Borel structure on $G$, `picture_eq` gives equality
of their compact pictures as closed subspaces of the same $L^2(K)$.
The conclusion compares the spaces of restricted sections. The right
translation actions can depend on the weight.

The proof uses the ratio $d(m)=z(m)w(m^{-1})$. This is multiplicative
and trivial on `compactLevi`. Therefore the value of $d$ on the Levi
component of $p$ depends only on $pk$ for $p\in P$ and $k\in K$.
`exists_multiplier` uses `GaugeDescent.exists_continuous_compact_factor_descent`
to obtain a continuous function $F$ on $G$ with these values. It is one
on $K$, and $F(i(m)ug)=d(m)F(g)$ by the projection law. Multiplication by
$F$ carries $w$-covariant sections to $z$-covariant sections without
changing their restrictions. `restriction_le` records this inclusion of
images before completion. Reversing the weights gives equality, which
persists after taking closures.

This is a derived compact-picture comparison for induction with variable
twists in the outside terms of Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10), Lemma 3.2 and the discussion on p. 45.
It applies in particular when the twists factor through a character
logarithm that vanishes on compact subgroups.
