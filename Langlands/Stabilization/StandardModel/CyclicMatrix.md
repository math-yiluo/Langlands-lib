# Extending matrix powers to the product group

Lift the interpolated entries of the powers of \(g\) to the torus
times the line. The resulting matrix family \(M\) satisfies
\(M(xy)=M(x)M(y)\) when both arguments are powers of the generator.
For one such argument fixed, both sides have entries in the function
space of `CyclicFunctions`. Uniqueness extends equality to every
value of the other argument. Repeating this reasoning proves the
identity on the full product.

The value at the identity is the identity matrix. The resulting
monoid homomorphism from a group therefore lifts to the units.
Every defining polynomial of the ambient algebraic group vanishes
on the generator powers, and hence everywhere by the same uniqueness
argument. This gives `extend`.
