# Proof of invariance under an ambient twist

`ambientTwist` first transports \(\tau\) to the literal Levi of the
two parabolics. The hypothesis on the ambient character identifies
its restriction with this transport. Multiplicativity of
`parameterTransport` identifies the image of \(\tau z\) with the
product of the two transported parameters.

Apply `domain_eq_top_ambientParameter_iff` to the two radicals and
`pairQuotientMeasure`. This proves the equivalence of the two full
domain conditions. Apply `standardCompactOperator_ambientParameter`
with the same measure, the radical and intersection Haar measures
defining it and the given compact factorizations. The character
multiplication on the inductions restricts to the identity on the
compact subgroup. The two compact operators therefore agree.

For the last step, `compare` treats an arbitrary rational family
with these translation identities. The nonempty open set \(D\)
inside the domain also lies inside its inverse image under translation.
On \(D\) the operator equality gives a commutative square with identity
vertical maps. `rationalOperatorContinuationData_translation_natural`
extends this square to every point where the first denominator at
\(\tau z\) and the second at \(z\) are nonzero. Removing the identity
maps gives the stated equality.
