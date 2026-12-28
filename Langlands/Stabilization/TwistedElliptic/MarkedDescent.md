# Descent of the dual point and ellipticity

Write $T$ for the new endoscopic torus and $J$ for the original index.
Let $w$ be the map on quotient points induced by the frame and $m$ its map
on fixed cocharacters. The original marking is denoted by $j_H$. Suppose
that $i f=\operatorname{Int}(y)j_H w$ on geometric points, as in
`MarkedFrameStatement`.

## The Galois discrepancy

For $\sigma$ in the Galois group, the discrepancy $d_\sigma$ satisfies
$d_\sigma(\sigma w(a))=w(\sigma a)$. Acting by $\sigma$ on the marking
identity shows that $y^{-1}\sigma(y)$ induces $d_\sigma$ on the original
marked torus. The normalizer characterization in `EndoscopicWeylProof`
puts it in the original endoscopic Weyl group.

By `weyl_le_stabilizer`, choose a geometric representative $e_\sigma$ of
this action preserving the character on fixed cocharacters. For the
quotient isomorphism $e$ of the frame, $e_\sigma\circ {}^\sigma e=e$
by equality on geometric points. Apply the preservation property to
$\sigma(m z)$. After projection, the resulting cocharacter agrees with
$m(\sigma z)$ by the displayed identity and `move_push`. Injectivity of
projection identifies them. Since the old character is Galois invariant,
its pullback by $m$ is invariant too, giving the new dual point.

## Ellipticity

For a rational cocharacter $c$ of the new quotient torus, $i f c$ takes
central values by the ellipticity hypothesis on $i$. Conjugation by $y$
therefore drops out of the point identity. Injectivity of $j_H$ implies
that $w c$ is Galois equivariant on points.

Apply this to the projection of a rational cocharacter of the new fixed
torus. Its image under $m$ projects to a Galois-fixed cocharacter, by the
point identity, equality of maps on split tori and the formula for Galois
conjugation on composites. Injectivity of projection shows that the image
under $m$ itself is fixed. By `galoisInvariantLattices` it descends, and
anisotropy of the original fixed torus makes it zero. The equivalence $m$
and injectivity of base change give vanishing on the new torus as well.
The cocharacter criterion now proves anisotropy.
