# An integral conjugator on a closed twisted orbit

Over an algebraically closed field $K$, let $G$ be an affine group scheme of
locally finite type whose coordinate algebra $B$ is a domain. Write
$P^g=g^{-1}P\theta(g)$ for the right action `act` and write `orb` for this
action on the image of a fixed $q\in G(K)$. `ClosedClass` asks that the
orbit in $G(K)$ be precisely the rational points of a closed subset of $G$.
For an algebraically closed extension $U$ with valuation subring $V$ containing
$K$, `OrbitInertia.liftOrbit` proves that if $p\in G(V)$ becomes $q^g$ over
$U$, then $p=q^b$ for some $b\in G(V)$.

The proof uses the coordinate equivalence `Lie.pointCoordinates`. For any
closed subset of $G$, `equations` pulls it back through `Lie.coordinateIso`
and expresses it as a zero locus. Membership of a field-valued point is then
vanishing of the same set of coordinates over every extension. Evaluating
`orb` at the universal point gives the orbit pullback $T:B\to B$. Naturality
identifies evaluation of $T(a)$ at $g$ with evaluation of $a$ at $q^g$.

Apply `liftOnOpen` to $T(B)\subset B$. Choose $a\in B$ lifting its nonzero
denominator. The restriction of evaluation at $g$ to $T(B)$ lands in $V$
because $p$ is integral. If $a(p)$ is a unit, `denominator` extends this
restriction to a map $B\to V$. The map respects $K$ since $T$ fixes the
scalars. The corresponding point is the desired conjugator in this case.

To make the denominator a unit, take a maximal ideal of $B$ containing the
inverse image under $p$ of the maximal ideal of $V$. The Nullstellensatz
provides a rational point $y$ with this kernel. Every equation of the closed
orbit pulls back under $T$ to zero, since it vanishes on $G(K)$ and $B$ is
reduced. Thus it vanishes at $p$ by the equality over $U$, and hence at $y$.
Closedness gives $y=q^v$ for some $v\in G(K)$. This is the specialization in
`specialize`.

Since $T(a)\ne0$, another use of the Nullstellensatz gives $w\in G(K)$ with
$a(q^w)\ne0$. Put $z=v^{-1}w$. If $a(p^z)$ were a nonunit, the translated
coordinate would vanish at $y$, contradicting $y^z=q^w$. Lift $p^z$ by the
preceding argument, then multiply the resulting conjugator on the right by
$z^{-1}$.
