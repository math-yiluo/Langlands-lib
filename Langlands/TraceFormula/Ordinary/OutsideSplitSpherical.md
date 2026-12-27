# Local spherical characters of the diagonal Levi of SL₂

This module verifies the two local transform hypotheses of
`Satake.exists_unitary_of_hasLabel` for `SplitDual.spectrum`. It uses the
split torus realization of `OutsideSplitSpectrum` for the outside classes
in Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–43.

The coordinate identifies the local points with the multiplicative group
of the completion. `primePoint` has coordinate the chosen uniformizer.
`level_remainder` divides an arbitrary point by the power of `primePoint`
given by its order. The resulting coordinate has order zero by
`ord_uniformizerUnit_zpow_inv_mul`, hence belongs to the unit level.
Consequently a complex multiplicative character trivial on the level
equals `eigen` at the parameter given by its value at `primePoint`.

Every double coset has a singleton transversal by commutativity. The
spherical equation on those transversals first identifies the normalized
spherical function with its eigenvalue function and then proves
multiplicativity. Level invariance gives triviality there, so the preceding
calculation proves `satake_surjective`.

`eigen_star` computes the eigenvalue at the inverse conjugate parameter
as the conjugate eigenvalue at the inverse point, using integer powers.
The inverse adjoint of the diagonal matrix is the diagonal matrix of that
parameter by `star_torus`. With the singleton transversals both degrees
are one, proving `hermitian_transform` for every local class.
