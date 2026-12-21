# Uniform dimensions at fixed finite level

`canonical_profile_bound` proves `HasPolynomialProfileBound` for the closed
canonical selected subspace and the maximal compact of a real reductive
realization at infinity. The exponent is one. The constant can depend on the
finite level, the selection and the realization, but is independent of the
space of allowed profiles.

For an open subgroup of the finite adelic group, intersect the selected
space with the subspace of vectors fixed by that subgroup. This is closed
by continuity of the operators. The two adelic factors commute, so the
intersection is invariant at infinity. In `profile_bound_of_cut`, this
reduces the estimate to `linear_profile_bound` on the intersection. Its
hypotheses on a finite profile space amount to finite-dimensionality and a
common smooth infinitesimal character on the corresponding intersection
with `profileAtLevel`.

For the canonical action, joint continuity follows from isometry and
continuity of the orbits. The inclusion of the identity component is smooth
by `contMDiff_toInfinite`. To apply `canonicalSelectedProfile_finite`, we
need an adelic maximal compact with precisely the given compact at infinity.
Apply `goodPositionIwasawaCompact` to the identity parabolic. Conjugacy of
archimedean maximal compacts then gives an archimedean point by which to
conjugate the resulting adelic compact. The comap formula for conjugation
identifies its new infinite factor. This supplies both hypotheses on the
profile intersections for every open finite level.
