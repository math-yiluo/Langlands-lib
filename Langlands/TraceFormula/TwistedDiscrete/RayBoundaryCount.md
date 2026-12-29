# Eigenrow counting from one-sided tail pairings

Let $S(a)$ be an Arthur projection ray on the canonical automorphic quotient, and let $w_a$ denote the complementary projection. For a finite family of rows $e_i$ with spectral values $s_i$, `HasRayBoundaryData` assumes a formula for a pairing in which only the second row is truncated,

$$
\langle e_i,w_a e_k\rangle = \sum_j \int_{v_j a}^\infty e^{-(d_{ji}+d_{jk})t}
\langle b_{ji},b_{jk}\rangle\,dt, \qquad a\ge 0.
$$

The speeds are nonnegative and the rates positive. The vectors from different channels are orthogonal. For $b_{ji}\ne 0$ the threshold is $q_j=s_i+d_{ji}^2$. The dimension hypothesis bounds the rank of the map taking coefficients $x_i$ to $\sum_i x_i\sum_j b_{ji}$. The formula and rank bound are hypotheses. The argument does not require disjoint supports of the various faces or a separate projection for each face.

## Proof

`IsArthurProjectionRay.boundary_subspace` starts with orthonormal discrete eigenrows of one finite level, contained in the maximal compact at the finite places. Nesting and orthogonality identify the pairing of two tails with the one-sided pairing at the larger cutoff. This supplies `HasMovingThresholdExpansion`. At cutoff zero the row Gram matrix splits as the sum of the compressed Gram matrix and the initial tail Gram matrix.

`ThresholdTailGram` now gives a subspace of $S(0)$ of dimension at least the family size minus the boundary rank. Its elements are projections of combinations with zero joint boundary. The projection commutes with the finite level. For $s_i<R^2$ with $R>0$, the compressed energy inequality and the negligible boundary estimate from `MovingThresholdExpansion` give frame displacement at most $3R$ in the sense of `FrameDisplacement`. Orthogonality after shifting the cutoff comes from the ray.

`IsArthurProjectionRay.eigenrowBound` applies this to any orthonormal discrete eigenfamily whose closed span covers the fixed discrete part in a given submodule. A spectral window of radius $R\ge1$ uses the preceding bound with parameter $2R$. The trace class compressions at zero give a polynomial dimension bound at scale $6R$. Adding a polynomial bound on the boundary rank controls all finite low selections. The spanning argument of `ThresholdTruncationCount` transfers this to all low orthonormal eigenfamilies in the covered sector.
