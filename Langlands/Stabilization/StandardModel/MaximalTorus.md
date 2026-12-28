# Connected centralizers and the Weyl enumeration

The product of two commuting complex matrix tori is a torus. To realize
the product in the chart formalism, split the coordinates of a larger
torus into two blocks and multiply the corresponding matrices. Commutation
makes this a homomorphism. Its range is the subgroup join, since setting
one block to the identity recovers the other factor. Each entry is a
finite sum of products of reindexed Laurent polynomials, so
`LaurentImage.torus_range` supplies a chart even when the factors intersect.

Let $T$ be a maximal torus in $G^\circ$ for reductive $G$. The identity
component $C$ of the centralizer in $G$ is reductive by
`TorusCentralizer.reductive`. Every torus $U$ in $C$ gives a torus
$TU$ in $G^\circ$, hence lies in $T$ by maximality. Since $T$ centralizes
$C$, `ProjectionDeterminants.criterion` gives $C\le T$.

Given a based torus, `of_based` applies this inclusion to
`TorusNormalizer.exists_weyl` to obtain a full `WeylFibre G G`. This
step uses a supplied maximal torus and does not require conjugacy.
