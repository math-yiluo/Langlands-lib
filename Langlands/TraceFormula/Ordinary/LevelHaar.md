# Local Haar measures on the height domain

For the local tests and outside unit of Arthur, *A stable trace formula I*,
§1, p. 14 and §3, pp. 48–49, one needs compatible local quotient measures
at the chosen outside level. This module constructs them using the full
adelic Haar measure and the comparison in `LevelNormalization`.

## Height subgroups

`CentralFibre.closed_domain_map` treats the case when the subgroup $Z$
is the range of the adelic map attached to a morphism $B\to G$ with
$B$ connected reductive. By `mem_domain_map`, the global height domain is
the inverse image under the continuous character logarithm of the image
of the real character dual of $B$. That dual is finite dimensional by
restriction to the central split component and coordinates on the split
torus. Its linear image is thus closed.

For a level of a central datum let $D$ denote the local height group.
`supported` is the intersection of the global height group and the kernel
of the projection away from $V$. It is normal since the global height map
has commutative target. It is closed when the global height group is closed.
Extending by the identity off $V$ gives the topological group isomorphism
`supportedEquiv` from $D$ to this subgroup, with inverse the projection to $V$.

## Haar measures and normalization

Suppose $G$ is connected reductive and the global height group is closed.
The preceding isomorphism gives local compactness of $D$. The adelic Haar
measure is two-sided. The closed normal subgroup theorem therefore gives
two-sided Haar measure on `supported`. Its transport to $D$ proves
`exists_haar`. The same theorem applied to the closed central subgroup
$Z_V$ of $D$ makes its Haar measure two-sided. The existence theorem for
compatible quotient measures now supplies a Borel measure on
$Z_V\backslash D$ with the Weil formula (`exists_measures`).

Given a compatible Borel quotient measure $\nu$ on the norm-one group
modulo the central kernel, `exists_atLevel` applies `exists_scale_atLevel`
to this local construction. The resulting local quotient measure is
exactly the pushforward of $\nu$ restricted to the outside level set.
