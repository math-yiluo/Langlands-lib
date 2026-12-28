# Reductivity after dividing by a central subgroup

`QuotientComponents.reductive` proves that an algebraic matrix group receiving
a regular surjection with central kernel from a reductive group is reductive.
This verifies one of the structural conditions on the quotients used in the
sigma identities.

Let $U$ be a connected normal algebraic unipotent subgroup of the target and
$P$ its preimage. Every torus in $P$ maps trivially. Indeed a finite-order
unipotent element lies in the identity component of its finite cyclic group,
so it is trivial. The entries of the homomorphism on a torus are Laurent
polynomials. Density of torsion gives the assertion on the whole torus, which
is therefore central in the source.

Intersect $P$ with the common kernel of the projection determinants of the
source. This is a normal algebraic subgroup $D$. A torus in its identity
component is central by the preceding argument, hence trivial by
`ProjectionDeterminants.no_torus`. The connected group $D^0$ is therefore
unipotent, and reductivity of the source gives $D^0=1$.

On a dense subset of $P^0$, `CyclicCoordinates.decompose` writes the element
as a torus element times a unipotent element. The latter has trivial projection
determinants and belongs to $D^0$ by unipotent interpolation. Both factors
map trivially. Closedness of the kernel extends this to all of $P^0$. Applying
`QuotientComponents.image` to the restriction onto $U$ now gives $U=1$.
