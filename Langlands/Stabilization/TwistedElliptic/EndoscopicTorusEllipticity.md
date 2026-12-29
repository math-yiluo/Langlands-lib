# A centralizer criterion for ellipticity after transport

Let $M$ be a stable model at a geometric point $q$ for a quasi-split chart
over a number field $F$, with inclusion $i:I\hookrightarrow G^*$. Let
$a:S\to I$ be an $F$-homomorphism from an $F$-torus. Assume that every
$F$-cocharacter of $G^*$ landing in $I$ and centralizing the image of $S$
is central in $G^*$. These conditions are imposed on subgroup functors.

Write $T$ for the ambient torus of an endoscopic torus $Y$. Suppose a
geometric point $y$ of $G^*$ satisfies the following conditions on geometric
points.

* $y^{-1}q\theta^*(y)$ belongs to $T$.
* $y^{-1}\sigma(y)$ belongs to $T$ for every Galois element $\sigma$.
* $y^{-1}i(a(S))y$ is contained in $T$.

`EndoscopicTorusEllipticityStatement` concludes that $Y$ is elliptic,
meaning its torus `Usc` of fixed points on the simply connected cover
is anisotropic over $F$.

This internal criterion relates the cocharacter condition used in choosing a
torus of the stable centralizer to the ellipticity condition in
`EndoscopicPairStatement`. The middle hypothesis makes conjugation by $y$
on $T$ Galois equivariant, allowing rational cocharacters of the fixed torus
to be tested in the original stable model.
