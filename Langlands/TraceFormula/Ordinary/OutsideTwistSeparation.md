# Separating the signed central characters

In the ordered products for Arthur, *A stable trace formula I*, §3, p. 42,
the differentials of the unramified twists can distinguish weights. This
module derives that criterion for the central characters in `Satake.Products.pair`.

`Satake.TwistMap` at an outside place assigns a fixed central element to each
continuous real linear functional $t$ on the weight space. Its defining condition
is simultaneous evaluation on the original weights by the unramified Euler
arguments at $t(w)$. No differentiability of this assignment is assumed.
`CentralTwist.signed` gives the evaluation on the inverse characters as well.

`EulerBlock.argument_deriv_zero` differentiates the explicit exponential along
$u\mapsto ux$ at zero. The derivative is $-i x\,\mathrm{scale}\,\log q$.
Equality of arguments for all $u$ and the same residue cardinality thus implies
equality of the scaled parameters, since $q>1$. If two signed characters
coincide, applying this observation to the multiples of each inner product
functional identifies the two `signedVector` values. `TwistMap.separates`
therefore derives character injectivity from vector injectivity.

`signedVector_injective` gives a sufficient condition. The original vectors
lie in an open half space through the origin and all their tests have a common
nonzero scale. Cancelling the scale identifies equal vectors for equal signs,
while the half space rules out opposite signs. `signedVector_chamber` obtains
this half space from the point defining a reference chamber and the positivity
of the root scaling factors. The existence of the simultaneous twists is input.
