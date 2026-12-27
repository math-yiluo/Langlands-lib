# Reduction of the adelic enlargement to reductivity of the neutral centralizer

`AdelicEnlargementReductionStatement` says that
[`StableIdentityReductiveStatement`](TorusResolutionSteps.md) implies
[`AdelicEnlargementStatement`](AdelicCosetEnlargement.md) in the same universe.
Thus reductivity of the identity component of each stable centralizer in
characteristic zero suffices to construct the connected pair for every
resolution of a quasi-semisimple rational point over a number field.

This implication comes from applying the construction in
[`CentralEnlargement`](CentralEnlargement.md) to the original group $G$ and
its stable centralizer $I$. The group $I$ is generated as a closed subgroup by
$I^\circ$ and the twisted centre, by `Centralizer.range_stableι_le` and
`Centralizer.range_identityComponent_full_le` in
[`StableModelGenerationProof`](StableModelGenerationProof.md). In the quotient
of $G\times Z$ by the antidiagonal twisted centre, the image of $I^\circ\times Z$
is therefore the enlarged stabilizer. Reductivity of $I^\circ$ gives the
required reductivity of this image. The torus construction uses the chosen
resolution and keeps its quotient torus.
