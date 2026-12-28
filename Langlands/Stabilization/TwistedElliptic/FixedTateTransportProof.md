# Transport of fixed Tate classes

`fixedTateTransport` proves `FixedTateTransportStatement` of
[MarkedTorusSteps](MarkedTorusSteps.md), assuming `GeometricCharacterStatement`
and `PreCharacterStatement`. For good indices $I,J$ with a transport $C$, suppose
a geometric lift matches fixed cocharacters $\nu,\nu'$. The images of their Tate
classes under the two fixed-torus arrows agree after applying $C$ to the first.

## A boundary on middle cocycles

The calculation in `FixedTate.compare_middle` works for any transport $\varphi$
between coefficient complexes $D,E$. Let $z$ be a locally constant multiplicative
one-cocycle with values in $M$. Suppose the input and comparison cycles have middle
coordinates $p(z_\sigma)$ and $q(z_\sigma)$ respectively and trivial outer
coordinates. Assume a homomorphism $h:M\to E.A$ satisfies

$$
 \varphi.b(p(m))=q(m) E.f(h(m)),\qquad
 \sigma h(m)=h(\sigma m)\varphi.U_\sigma(p(m)).
$$

Divide the transported cycle by the comparison cycle. Its middle coordinate is
$E.f(h(z_\sigma))$ and its last coordinate is trivial. The first coordinate is

$$
 \varphi.U_\sigma(p(z_\tau))=
 \frac{\sigma h(z_\tau) h(z_\sigma)}{h(z_{\sigma\tau})},
$$

by the second identity and the cocycle law. Thus the ratio is the boundary of
$(h\circ z,1)$, and the classes agree in the quotient.

## Application to the tori

Choose a correction and an induced transport from the hypotheses on $C$.
`FixedTate.common` in [FixedTateGeometry](FixedTateGeometry.md) lifts the two
cocharacters to $x$ on a common anisotropic torus $S$ with projections to the
fixed tori. The Tate equivalence for $S$ gives a class $t$ over $x$.
`image_eq` uses functoriality from `PreCharacterStatement` and uniqueness
from the Tate equivalences of the fixed tori to identify the prescribed classes
with the two images of $t$.

`compare_from_common` chooses a locally constant cocycle for $t$. For each
projection, `middle_class` follows the image through `fromFixed` and `toPre`,
obtaining a middle cycle as above. The geometric factorization on $S$ supplies
$h$ on adelic classes. Its two identities are `first_identity` and
`second_identity` from [FixedTateClasses](FixedTateClasses.md). Applying
`compare_middle` gives the equality for the induced transport, whose action in
degree zero is $C$ by assumption.
