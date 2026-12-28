# Characters and determinants under torus isogenies

`TorusIsogeny` records a surjection between coordinate tori with finite
kernel and an integral pullback on characters compatible with evaluation.
The results are auxiliary to the Weyl comparison for central quotients.

Pullback is injective by surjectivity on points and separation of
characters. This bounds the target rank by the source rank. For the
other inequality, if the kernel has order $k$, the map is injective
on the $(k+1)$-torsion, since the kernel is killed by $k$. Counting
these roots of unity bounds the source rank by the target rank (`torsion`),
which gives equality together with the first inequality. The integral pullback
therefore has nonzero determinant, and its image has finite index.

`descend` proves that a character trivial on the kernel is in the
image of pullback. Otherwise its nonzero class in the finite quotient
of character lattices is detected by a homomorphism to the complex
units. By `TorusLattice.evaluate_surjective` this homomorphism, composed
with the quotient map, is evaluation at a torus point. Compatibility
puts the point in the kernel, contrary to the hypothesis.

`det_equal` takes two integral actions intertwined by pullback. For
their differences from the identity, multiplicativity and cancellation
of the nonzero pullback determinant give equal determinants.
