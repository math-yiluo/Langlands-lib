# Reductivity via the closed orbit

`twistedCentralizerReductive` proves `TwistedCentralizerReductiveStatement`.
The full centralizer is a closed subgroup because it represents the fixed
subgroup of an endomorphism of a separated group. Composition with the
identity component inclusion proves the first assertion.

For the second assertion, work first over the algebraic closure.
`TwistedCentralizer.orbit_formula` writes the orbit morphism on all test
schemes as \(g\mapsto gs\theta(g)^{-1}\). Two inputs \(g,h\) have the same
image exactly when \(g^{-1}h\) is fixed by
\(\operatorname{Int}(s)\theta\). This verifies the fiber condition for the
homogeneous quotient.

`twistedClassZariskiClosed` gives a closed subset whose rational points
are precisely the twisted class. Inverting the conjugator converts its
convention to the formula above. The full image of the orbit morphism
lies in that closed subset, since otherwise its inverse image of the
complement would contain a closed point, hence a rational point. Every
rational point of the closure of the image thus lifts along the orbit
map. The constructible image criterion
`CentralizerProduct.isClosed_range_of_rational_closure_points` shows that
the image is closed.

`SchemeAction.quotientOfClosedAffineOrbit` realizes the homogeneous
quotient as this closed orbit in the affine group. Applying
`affineHomogeneousQuotientReductive` proves reductivity of the identity
component. The fixed subgroup and the identity component commute with
the scalar extension used here, so `IsConnectedReductive.of_fieldExtension`
gives the assertion over the original field.
