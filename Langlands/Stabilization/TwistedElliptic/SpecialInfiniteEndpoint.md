# Infinite components of a transporter

In the argument of J.-P. Labesse, *Stable twisted trace formula: elliptic
terms* (2004), V.3.1, p. 527, the transporter changes at finite places.
The definition `Enlargement.Variation` in `SpecialObstruction` asks for
control of the resulting endpoint in the original group. This module proves
the elementary implication needed to pass between the two assertions.

For an infinite place $w$ of the number field $F$, `Adelic.infiniteProjection`
acts on the adelic tensor factor and leaves $\bar F$ fixed. Thus
`Adelic.atInfinity` takes a geometric adelic point to a point over
$\bar F\otimes_F F_w$. It commutes with homomorphisms of groups by
associativity. `atInfinity_extend` checks that first extending an ordinary
adelic point and then applying this operation gives the extension of its
$w$-component by the inclusion of the second tensor factor.

Let $D$ be the inner form and $P$ the connected enlargement of IV.2.
`Enlargement.endpoint_eq_at_infinity` takes two transporters satisfying
`P.IsTransporter`, with endpoints $\delta$ and $\delta'$. If the two
transporters agree over $\bar F\otimes_F F_w$, apply `atInfinity` to
the equality between the left sides of their twisted conjugation equations.
Both outer factors agree, including the twisted factor by naturality.
Cancel these and use that the closed embedding of the quasi-split group in
the enlargement is a monomorphism.

It remains to recover the original endpoint from its chart value. In
`TwistedInnerForm.atInfinitePlace_eq_of_phiAdelic`, cancel the fixed origin
of the chart. The linear part is injective after specialization by
`atInfinity_psiAdelic_inj`, which uses the inverse geometric group
isomorphism and naturality of the affine base-change equivalence. Finally,
$F_w\to\bar F\otimes_F F_w$ is injective. Since the original connected
reductive group is affine, equality after this scalar extension implies
$\delta_w=\delta'_w$.
