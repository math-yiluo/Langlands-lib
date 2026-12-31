# Elliptic toral transport

`EndoscopicPairTransportStatement` separates geometric transport and rationality
from the identification of special classes in the construction of endoscopic
pairs. It combines `EndoscopicTorusModelStatement`,
`EndoscopicTorusGeometricStatement`, `EllipticTorusTransportStatement`,
`ToralTransportDescentStatement` and `EndoscopicTorusDescentStatement` in
the setting of `EndoscopicPairStatement` over number fields. This is an
internal formulation of the torus step motivated by Labesse, *Stable twisted
trace formula* (2004), §IV.3.3.

Every admissible torus has an endoscopic torus model with the same subgroup
functor, and every model satisfies `Geometric`. Fix a twisted inner form
$D$ with connected reductive source and a special datum $X$ at $q$.
If $X$ is elliptic, there are an elliptic admissible model $Y$, a geometric
transporter $d$ and a point $x$ of its torus over the algebraic closure with
$$
 Y(x)=d^{-1}q\theta^*(d),\qquad
 d^{-1}\sigma(d)\in Y(\overline F),\qquad
 \sigma(d)d^{-1}\in J_q
$$
for every Galois element $\sigma$. Here $Y(x)$ denotes `Y.incl x`.
The point $x$ satisfies `ToralDescent` and its conorm is rational for the
central twist of $D$. When $I_q$ is commutative, the same $d$ gives
`D.Identifies` from $q$ to $Y(x)$. Independently of ellipticity, any torus
point mapping to $q$ itself satisfies toral descent.

`SpecialData.HasIdentifiedTorus` asks for an elliptic torus containing a
representative identified with the given special point. The representative
and transporter may be chosen afresh. `EllipticTorusIdentificationStatement`
requires this for every elliptic special datum with connected reductive source.
It isolates the additional hypothesis used by `EndoscopicPairStatement`.
Rationality of the conorm alone supplies no transport of the character on
the relative class group. See `UnitaryTorusObstruction` for the matrix
obstruction and the auxiliary hypotheses of its proposed group application.
