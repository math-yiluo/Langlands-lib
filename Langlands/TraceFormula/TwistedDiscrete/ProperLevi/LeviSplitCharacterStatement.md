# Restricting ambient characters to a Levi split component

For a presented rational parabolic $P=MU$ in a connected reductive group
$G$ over a number field, let $A_M$ and $A_G$ denote the canonical positive
split components. Two circle-valued group homomorphisms on $G(\mathbb A_F)$
which agree on $A_G$ agree on the image of $A_M$. The characters are both
defined on the **ambient group**. Neither continuity nor rational
triviality is assumed.

## Mathematical origin

The statement is derived from the relative Weyl norm in
`Langlands.GroupScheme.Rational.WeylTorusNorm`. In the maximal split torus
of the presentation, the product of the Weyl translates of a positive
point is positive and central. The key algebraic input is
`relativeWeylTorusNorm_isCentral`, using relative root reflections.
Each factor has the same value under an ambient character by conjugation.
For a given element of $A_M$ one can apply this argument to a positive
$|W|$-th root in the split component. This avoids taking roots of an
equality in the circle. This module states the comparison.

The application is to the central transformation in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
With $\tau=\operatorname{Ad}(u)$, compare $\xi\circ\tau$ and $\xi\omega$.
Equality on $A_G$ then gives exactly the unitary factor needed on $A_M$
when transporting normalized sections from $P$ to $u.P$.
