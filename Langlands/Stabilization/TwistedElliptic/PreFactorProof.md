# Factorization through the pre-endoscopic torus

`preFactor` proves the first factorization of Labesse, *Stable twisted trace formula: elliptic terms*, Lemma II.4.4, pp. 495–496, in the form `PreFactorStatement`. The map $g:S_{\rm sc}\to U_{\rm sc}$ is compatible with the alignment, and $\kappa$ kills the image of $g_*$ on geometric cocharacters.

The proof applies `preFactor_of_stableCorootImage` to `stableCorootImage`. The latter computes the possible images of the coroots of the simply connected derived cover of the connected stable centralizer. An image equal to a norm coroot $b$ has $\kappa(b)=1$ and belongs to the pre-endoscopic lattice. For an image $2b$ the restricted root is multipliable and $\kappa(b)^2=1$. If $\kappa(b)=1$, the lattice contains $b$ and hence $2b$. If $\kappa(b)=-1$, the doubled coroot itself is a generator.

As shown in `PreFactorReduction`, the coroots generate the full source cocharacter lattice over the integers. The resulting lift through the lattice of the specified pre-endoscopic torus is Galois equivariant by injectivity of the map of lattices. Realization over the base field gives the homomorphism $j$ satisfying $P.i\circ j=g$.
