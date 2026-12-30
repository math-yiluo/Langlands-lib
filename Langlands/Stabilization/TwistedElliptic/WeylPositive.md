# A rational strictly dominant cocharacter

For a split pinning let \(2\rho^\vee\) denote the sum of the coroots
indexed by the positive roots. The pairing with a simple root is twice
its height, hence two. This gives `WeylRestriction.dominant`.

`WeylRestriction.positive` starts with a Galois-compatible pinning over
\(K/k\). Transport \(2\rho^\vee\) to the base change of the rational
torus by the torus isomorphism of the pinning data. The Galois action
permutes the positive roots and carries each transported coroot to the
coroot indexed by its image. Reindexing the finite sum proves that the
transported cocharacter is invariant.

`galoisInvariantLattices` then gives a cocharacter over \(k\). Composing
with the rational inclusion of the torus gives a cocharacter of the
ambient group whose scalar extension is `positiveCorootGm`. A rational
automorphism extending to the specified pinned automorphism fixes this
cocharacter. Indeed the pinned automorphism fixes `positiveCorootGm`,
and scalar extension is injective on cocharacters.
