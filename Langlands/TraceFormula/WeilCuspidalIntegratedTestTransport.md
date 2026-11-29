# Integrated cuspidal tests under the adelic Weil comparison

`WeilCuspidalIntegratedTestTransportStatement` uses the full
almost-everywhere cuspidal `L²` spaces of connected reductive groups
over number fields `K ⊆ L`, identified by the given adelic Weil
isomorphism. It assumes the parabolic dynamic statement and the
positive split-central quotient data on each side, with the positive
central subgroups matched by the adelic isomorphism. The ambient
measures are related by pushforward to a finite nonnegative multiple
of the upper measure.

The operator of an integrable upper test function, pulled back to
the lower adelic group, is conjugate to the upper cuspidal operator
up to that ambient measure factor. The conjugating continuous linear
equivalence `cuspidalEquiv` goes from the upper cuspidal space to the
lower one. In particular, the upper Hilbert–Schmidt condition implies
the lower Hilbert–Schmidt condition.

`weilCuspidalIntegratedTestTransport` evaluates the lower operator
on the image of an arbitrary upper vector. It uses covariance of
`cuspidalEquiv` under right translation, changes variables in the
Bochner integral and commutes the continuous linear equivalence
with integration. Conjugation by the two bounded maps and scalar
multiplication preserve the Hilbert–Schmidt property by
`isHilbertSchmidt_precomp`, `isHilbertSchmidt_postcomp` and
`isHilbertSchmidt_smul`.

The conjugacy is derived from `cuspidalEquiv_rightAction` and the
definition of `fullAEL2CuspidalIntegratedAction`. It transfers the
Hilbert–Schmidt hypothesis used in Getz–Hahn, *An Introduction to
Automorphic Representations* (2024), Lemma 9.3.3 and §9.4, to the
Weil-restricted cuspidal space.
