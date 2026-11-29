# Permutation of Weil-restricted cuspidal summands by an adelic twist

For a finite extension of number fields `L/K` and positive rank `r + 1`,
`WeilGeneralLinearCuspidalTwistPermutationStatement` uses the full
almost-everywhere cuspidal space of `Res_{L/K} GL₍ᵣ₊₁₎` on its positive
split-central quotient. It assumes the parabolic dynamic statement,
connected reductivity, the indicated central split torus with injective
character restriction of finite-index image, and right invariance of
norm-one Haar. The adelic twist is induced by an algebraic automorphism,
preserves the positive rational subgroup, and preserves the quotient
measure.

The proposition gives an internal Hilbert sum of complete, nonzero,
irreducible closed invariant subspaces of the cuspidal space and a
permutation of those subspaces. Ambient inverse pullback takes a vector
in each subspace into its assigned image. The ambient-value clause is
the one used in `GroupSchemeTwistedCuspidalSpectralExpansionStatement`.

`weilGeneralLinearCuspidalTwistPermutation` starts with
`weilGeneralLinearCuspidalDecomposition` and obtains completeness of each
summand by closedness. `groupSchemeCuspidalTwistEquiv` realizes the inverse
pullback as a surjective linear isometry of the cuspidal space, satisfying
covariance for the right action. Apply `hilbertSumTwistPermutation` to
this isometry, using `weilGeneralLinearCuspidalMultiplicityOne` to give
uniqueness of equivariantly isometric summands. The resulting equality
of submodule images gives membership in the assigned summand, and the
isometry's ambient-value identity gives the required formula.

Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ
en caractéristique non nulle* (2011), II.6.4, printed p. 120 (PDF p. 128),
use multiplicity one and the covariance of the pullback when passing to
the fixed cuspidal summands in the twisted trace. This proposition derives
the permutation for the Weil restriction and the Hilbert spaces of the
positive split-central quotient.

Source ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
