# Conjugation and descent of a marked torus

`map_pair` transports a root datum witnessing an absolute root and coroot
pair along an isomorphism of geometric tori and a compatible automorphism
of the ambient geometric group. Applying it in both directions gives
`pairs_iff`. Characters are precomposed with the inverse and cocharacters
are postcomposed with the forward map.

Write $S$ for the old endoscopic torus. Suppose $x$ is a geometric point
of the ambient group fixed by the twist and each $x^{-1}\sigma(x)$ acts
on $S$ as in `Carries`. Conjugating the given preserved Borel pair by $x$
produces another preserved pair because the two automorphisms commute.
The conjugate of the full torus is stable under Galois. Indeed, for every
point $s$ on the old torus,

$$ \sigma(x s x^{-1}) = x\,(x^{-1}\sigma(x))\,\sigma(s)\,(x^{-1}\sigma(x))^{-1} x^{-1}. $$

The middle conjugation stays on the old torus. Smoothness gives reducedness
over the algebraic closure, so the pointwise criterion for invariant closed
subgroups gives the overlap equality needed to descend the maximal torus.
The preserved pair then proves admissibility. `obtain_torus_of_data` applies
the construction clause of `TorusData` and compares the closed
embeddings with equal geometric range to recover the full torus isomorphism.
`obtain_torus` takes this clause from `EndoscopicPairStatement`.
