# Rational conorms after geometric transport

`ToralTransportDescentStatement` concerns the step of forming a rational
conorm in the construction of endoscopic triples in Labesse, *Stable twisted
trace formula* (2004), §IV.3. It is a consequence of the special cochain
factorization of III.4.4 and the centralizer property of an admissible torus.

Let $q$ be special and write $r=d^{-1}q\theta^*(d)$ in an admissible torus
$T$ over the number field. Suppose $u_\sigma=d^{-1}\sigma(d)$ belongs to
$T$ for each Galois element. The conclusion gives toral descent of $r$ and
rationality of its conorm with respect to the central twist of the inner
form. More precisely, for each $\sigma$ there is $a_\sigma\in T$ with

$$
 a_\sigma u_\sigma^{-1}\in Z(J_r),\qquad
 \sigma(r)=z_\sigma a_\sigma^{-1}r\theta^*(a_\sigma).
$$

The elliptic geometric transporter of `EllipticTorusTransportStatement`
satisfies the hypotheses. This gives a rational conorm even when the
stable centralizer is noncommutative. The statement leaves open whether
$d$ identifies the two points as special points. The latter would require
descent by elements of $Z(J_r)$ itself by `ToralCentralDescentStatement`
when the initial point is equipped with its special data.
