# The full cuspidal Hilbert sum for Weil-restricted GLₙ

For number fields `K ⊆ L` and positive rank `r + 1`, the propositions
concern the full almost-everywhere cuspidal `L²` space of the Weil
restriction of `GL₍ᵣ₊₁₎` to `K`. They assume the parabolic dynamic
statement and connected reductivity of the Weil restriction. The positive
split-central quotient uses a given central split torus with injective
character restriction of finite-index image and right-invariant norm-one
Haar measure.

`WeilGeneralLinearCuspidalCompactnessStatement` asserts compactness of the
integrated right action for each compactly supported continuous weight,
with its integrability witness for the chosen Haar measure.
`WeilGeneralLinearCuspidalDecompositionStatement` gives an internal
Hilbert sum of nonzero closed irreducible subspaces for the same right
action. Each isometric equivalence class of summands for the action has
finite multiplicity.

`weilGeneralLinearCuspidalCompactness` uses `map_positiveImage` and
`cuspidalEquiv` to identify this space with the cuspidal space for
`GL₍ᵣ₊₁₎` over `L` with its scalar split torus. The ambient adelic group
isomorphism `a` pushes the chosen Haar measure to a scalar multiple of
upper-field Haar measure by regular Haar uniqueness. For a continuous
compact weight `f` downstairs, `f ∘ a.symm` is again continuous and
compactly supported. Change variables in the weighted orbit integral
and use `cuspidalEquiv_rightAction` to conjugate the integrated operators
by `cuspidalEquiv`. The upper operator is compact by
`generalLinearFullAEL2CuspidalCompactness`, so the lower operator is
compact by composition with the two continuous maps and scalar
multiplication.

`weilGeneralLinearCuspidalDecomposition` then applies
`groupSchemeFullAEL2CuspidalDecomposition`. The compactness-to-discreteness
step is the argument of Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Lemma 9.3.1 and Corollary 9.3.2, printed p. 247
(PDF p. 259). The Weil specialization uses the adelic and cuspidal
comparisons to transport compactness before applying that step.

Source ID `getz-hahn-2024-automorphic-representations`,
SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
