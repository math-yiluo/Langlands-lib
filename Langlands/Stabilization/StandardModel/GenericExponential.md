# Density of exponentials

`exists_curve` realizes each element passing the polynomial tests from
`EigenvalueGroup` as $\exp(V)$ for a tangent matrix $V$. This auxiliary
result uses the homomorphism from a torus times the additive group in
`CyclicCoordinates.extend`. Its distinguished generator maps to the
given element. Join the identity to the generator by the homomorphism
whose additive coordinate is $z$ and whose torus coordinates are
$\exp(z\log v_i)$. The logarithms here are chosen for the individual
coordinates $v_i$ of that generator.

The composite is differentiable by the Laurent and polynomial
description of its entries. Its derivative at zero is tangent, and
`ExponentialQuotient.unique` identifies the composite with the
exponential curve for that derivative. The density result of
`CentralToriCriterion` now proves that the exponentials are dense for
the usual topology in a connected algebraic group.

Consequently a set containing the identity whose vanishing ideal is
stable under all the derivatives $M\mapsto MV$ for tangent $V$ tests
all polynomial identities of the group. Indeed `TangentExp.Stable.zero`
gives vanishing on the exponentials, and polynomial zero sets are closed.
