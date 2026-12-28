# Changing elliptic representatives

`EllipticIndependence.independent` justifies the use of a transversal
in Arthur, *Unipotent Automorphic Representations: Global Motivation*,
§8, (8.2), p. 55. The assertion uses the support and central quotient
laws for the family of constants.

If conjugation carries one matrix subgroup to another, the corresponding
isomorphism and its inverse are continuous, so the isomorphism sends
identity components onto identity components. Taking indices gives
equality of component orders. Polynomial translation gives regularity
of the matrix entries, and `Algebraic.range` transports algebraicity.
To transport reductivity, pull a connected normal unipotent subgroup
back by conjugation. The power of a conjugate is the conjugate of the
power, so nilpotence of the difference from the identity is preserved.
Reductivity of the original group makes this pullback trivial.

For a nonzero constant, support puts the corresponding subgroup in the
connected reductive case. Applying the quotient law to conjugation,
whose kernel is trivial, gives the same constant at the conjugate
subgroup. This argument works in either direction and covers all cases
where at least one constant is nonzero.

The defining uniqueness in `EllReps` matches each representative to
the unique conjugate in the other transversal. The inverse match uses
the inverse conjugating element. The centralizers in the neutral group
are carried onto each other, so both the component order and the
constant of the identity component agree term by term.
