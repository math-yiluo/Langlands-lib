# Residual eigenbasis bounds

Fix induction data, an elliptic frame and a standard parabolic family.
`ResidualEigenbasisBounds` asks for a total orthonormal family of residual
eigenvectors at each compact open finite level, with eigenvalues at least
one and automorphic representatives in the sense of `RepresentsEigenrow`.
For each upper bound on the eigenvalues, the representatives in that window
must satisfy three estimates.

* A single growth exponent works for all enveloping algebra derivatives.
  The multiplicative constants can depend on the derivative and the vector.
* The dimensions of the positive split orbit spans of the proper constant
  terms are uniformly bounded.
* Each representative is reproduced by right convolution with a linear
  combination of a fixed finite list of adelic tests. The coefficients are
  bounded uniformly across the window.

`canonicalCompactTests_of_residualEigenbasisBounds` uses a maximal compact in
Iwasawa position with positive torus compatibility, an adapted frame, a
positive-size embedding and a norm-one Lie atlas. The representative of each
row is square integrable at the full parabolic by
`mem_ellipticForms_of_representative`. Its finite invariance and growth put
it in the required Fréchet space. The dimension bound now gives the strict
orbit lists by `strictOrbitBound_of_dimension`. Thus
`finite_of_strictOrbitFamily` gives finitely many basis indices in the
window. Orthogonality to every other basis vector shows that the entire
residual spectral window is finite dimensional. This is the finite coordinate
argument of `ResidualConstantTerms` and yields `CanonicalCompactTests`.

`canonicalCompactTests_of_eigenbasisBounds` assumes the bounds for all
positive-size induction data in the specified Iwasawa position and all
adapted frames. It chooses a compatible compact, replaces an affine embedding
by a positive-size one, and uses the canonical smooth dimension to obtain the
atlas and an adapted frame. Both compactness conclusions are conditional on
the eigenbasis bounds.
