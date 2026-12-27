# Character lattices in matrix charts

Let $S$ be a split torus with a closed matrix representation. Assume the
chart for its matrix image agrees with an isomorphism $e$ of the chart
points onto $S(\mathbb C)$. `MatrixChart.lattice` identifies the integral
exponents with the character lattice of $S$, compatibly with evaluation.

`regular` uses the surjection from the polynomial algebra on matrix and
inverse matrix entries onto the affine coordinate ring of $S$. Evaluate a
polynomial lifting the universal section of a character. Each variable
evaluates to a Laurent polynomial on the chart, so the result lies in the
span of the Laurent monomials. As the character is multiplicative, linear
independence of distinct multiplicative functions forces the result to be
one monomial. Its unique exponent depends additively on the character.
Reducedness and density of the complex points make this exponent map
injective.

For surjectivity, `onto` takes a hypothetical nonzero class of the quotient
by the image and uses `DualRealization.exists_char_ne_one` to separate it
from zero by a character with values in $\mathbb C^\times$. Pulling back
gives evaluation at a chart point by `TorusLattice.evaluate_surjective`.
All scheme characters are trivial there, so the corresponding point of
the split torus is the identity. This contradicts separation. Inverting
the exponent map now gives the desired integral linear equivalence.
