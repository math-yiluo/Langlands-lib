# Linearity of the ordinary discrete distribution

This is a consequence of the absolute character expansion in `DiscreteAt`,
corresponding to Arthur, *A stable trace formula I*, §3, pp. 39–40,
(3.5)–(3.6). It uses the same component measures and central projection.

On a continuous unitary model the integrand obtained by multiplying an
orbit by a compactly supported continuous test is continuous with compact
support. Additivity and homogeneity of the Bochner integral give
`integrated_add` and `integrated_smul` on the irreducible subspace.
`operatorTrace_add` and `operatorTrace_smul` then give the corresponding
character identities for trace-class inputs.

For a class in the tagged support, `DiscreteComponent.traceable` supplies
trace class from the translate estimates. The choice of lift is linear,
so the character identities apply to `Level.value`. The proofs of
`discreteAt_add` and `discreteAt_smul` combine the `HasSum` identities on
the same support and use uniqueness of the sum. They assume the estimates
on each test appearing in the identity, including its left side. Given
these estimates for all tests at a level, `discreteAtLinear` bundles the
result as a complex linear form on the finite product of test spaces.
