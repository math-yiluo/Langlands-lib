# Spherical Hecke isolation for matching cuspidal tests

Insert finitely many spherical corner tests outside the displayed finite set.
The full split operator has range in the closed cuspidal subspace. Its trace is
the sum of the traces on the irreducible cuspidal summands by
`hasSum_restrictedSpectralWeights_of_range`. On the division side the full
quotient already has the Hilbert decomposition. The two traces agree up to the
fixed Haar scale. The spherical insertions multiply the summand coefficients
by the characters of the corresponding one-dimensional fixed spaces.

`hasSum_matchingCuspidalSpectra_in_sphericalClass` uses the bounded character
separation argument to restrict this identity to the shared spherical Hecke
class. For a split class consisting of a single summand,
`hasSum_matchingCuspidalSpectra_in_infiniteClass` further restricts the division
sum to the common archimedean constituent. The remaining coefficients are
products of finite traces. This is the character-separation step of the global
comparison of Deligne–Kazhdan–Vignéras, §C.1, here for a split test that is cuspidal at
a division place.
