# Equivalent elliptic pairs and the marked torus

`endoscopicEquivalence` proves `EndoscopicEquivalenceStatement`, the two
assertions of Labesse IV.3.2 formulated in `EndoscopicEquivalence`. It uses
`endoscopicEquivalenceReduction` to assemble the following arguments.

For a given equivalence, the geometric comparison identifies the endoscopic
root and coroot pairs. Its Galois discrepancies belong to the target
endoscopic Weyl group. Replacing the two endoscopic root systems by the
root systems of the chosen realizations gives precisely the hypotheses
of `weylComparison`. Since both groups are quasi-split, this gives an
isomorphism over the ground field and a geometric conjugator. The induced
map on the marked tori agrees with the given comparison up to that
conjugation.

For a prescribed elliptic maximal torus, `markedTorus` constructs an
equivalent pair using a new admissible index and transport of the descended
character. It realizes the new pair in the original group. Its marking
factors through the prescribed embedding by an isomorphism of tori over
the ground field. The compatible group isomorphism in this construction
is the identity.
