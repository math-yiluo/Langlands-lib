# Compact support on a full regular orbit

Let $H$ be the norm-one group, $C$ the norm-one twisted centralizer of the
regular point $d$, $Z$ the positive split centre and $U=Z^\theta$. Write
$g(x)=x^{-1}d\theta(x)$ and $s(z)=\theta(z)z^{-1}$. The product coordinates
of `fullOrbitProduct` identify the full orbit quotient with
$U\backslash Z\times C\backslash H$.

For a test region $\Omega$, `regularProductRegion` consists of pairs with
representatives $z,x$ such that some $cx$ for $c\in C$ has nonzero signed
flag weight and $u s(z)g(x)\in\Omega$ for some $u\in U$. The definition uses
the quotient representatives. `regularProductRegion_cover` gives compact
sets for the first coordinate and for lifts of the second whenever $\Omega$
is compact and `SplitRegular` holds.

Indeed, $g(cx)=g(x)$, so `regularFlagRegion_cover` applied at $cx$ gives a
lift $y$ in a fixed compact set $K$, modulo the rational stabilizer. Thus
$y$ represents the same $C$-coset as $x$ and $g(y)=g(x)$. The element
$u s(z)$ belongs to the compact set $Z\cap \Omega g(K)^{-1}$. Its class
is the image of the first coordinate under `movingShift`. The continuous
inverse of this map gives the required compact set in $U\backslash Z$.

`fullLeviMass` pulls the absolute cell sum of `RegularLeviMass` back from
the norm-one orbit. `leviMajorant` multiplies this quantity by the norm of
the test averaged over $U$ at the twisted conjugate. Descent of invariant
functions gives measurability for continuous tests. The majorant bounds
the norm of the full orbital integrand for every unitary character. Where
it is nonzero, both the height integral and the fixed central average have
nonzero integrands somewhere. These two witnesses give membership in the
image of `regularProductRegion`. This proves `leviMajorant_cover` and
`compactSupport_regular` uniformly over tests supported in $\Omega$ and
characters, at each fixed parameter. The compactness concerns the weighted
integrands and makes no assertion of properness for the unweighted orbit map.
