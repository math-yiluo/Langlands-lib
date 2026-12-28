# Separating characters by a finite-order point

For a finite set of integral exponent vectors, read each vector as
the coefficients of a polynomial. Evaluation at an integer outside
the finite union of the root sets of pairwise nonzero differences
gives an additive map to the integers separating the vectors.

Choose a primitive root of unity of order larger than the absolute
values of all pairwise differences of these evaluations. Sending a
vector to the indicated power of this root gives an additive map to
the multiplicative group in additive notation. By
`TorusLattice.evaluate_surjective` the map is evaluation at a torus
point. Its coordinates are powers of the root, and divisibility by
the order shows that the required character values remain distinct.
