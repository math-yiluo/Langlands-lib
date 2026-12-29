# Descent of the positive coroot sum for a compatible pinning

Let $K/k$ be a Galois extension and $G$ an affine group scheme over $k$
equipped with `GaloisCompatiblePinningData` over $K$. In particular
there is a split pinning of $G_K$ and an isomorphism from its torus
onto the extension of a $k$-torus $T$.

`PinnedCorootDescentStatement` says that the sum of the positive
coroots, transported by that isomorphism, is the base change of a
cocharacter of $T$ over $k$.

This internal result supplies a rational regular cocharacter for use
with the pinned twist of a quasi-split chart. The sum is fixed by
pinned automorphisms by `SplitPinning.Iso.positiveCorootSum_congr`.
For descent, the compatible pinning gives Galois transport of the simple
roots and coroots, and the simple-root pairings determine the sum within
the coroot span. This argument allows the pinning torus to be identified
with the extended torus by the specified isomorphism.
