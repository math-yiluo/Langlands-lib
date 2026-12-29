# Inertia and components of an integral twisted orbit

`TwistedOrbitInertiaStatement` is an internal uniformity assertion for the
geometric chart of `Prenorm` and the stable descents of `AdelicPrenorm`.
Its purpose is to test the component of a transporter discrepancy using
only finitely many integrality conditions on the orbit point and on
constants. It uses the convention for conjugation in `geomChart`.

Let $F$ be a number field, $K=\bar F$, and $L$ a quasi-split chart with
group $G$ and twist $\theta$. Suppose $q\in G(K)$ is quasi-semisimple,
meaning that $\operatorname{Int}(q)\theta$ preserves a Borel pair.
There are finite sets $D\subset K$ and $S\subset F[G]$ and a neighbourhood
$W$ of $1$ in $\operatorname{Gal}(K/F)$ with the following property.

Take an embedding $e:K\to E$ over $F$ into an algebraically closed field
in the same universe, a valuation subring $V\subset E$ containing $e(D)$,
and an $F$-automorphism $\tau$ of $E$ restricting along $e$ to some
$\sigma\in W$. Assume $\tau(x)-x\in\mathfrak m_V$ for every $x\in V$.
Write $a=e(q)$ and, for $g\in G(E)$, put
\[
 p=g^{-1}a\theta(g),\qquad c=g\tau(g)^{-1}.
\]
Suppose $s(p)\in V$ for every $s\in S$ and $c^{-1}a\theta(c)=a$.
Then for every $y\in G(K)$ with $r=y^{-1}q\theta(y)$ and every
`StableModel` at $r$, the element $e(y)^{-1}ce(y)$ lies in the image
of that model on $E$-points.

The stable subgroup in this assertion contains the identity component
of the full twisted centralizer, by the product construction in
`StableCentralizer`. The formula transports the discrepancy by ordinary
conjugation when the orbit point changes by twisted conjugation. The
three choices $D,W,S$ precede all the field, valuation, conjugator and
model choices. Neither a descent at $q$ nor integrality of $g$ is assumed.
