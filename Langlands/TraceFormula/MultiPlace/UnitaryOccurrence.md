# Hilbert-space isotypy from a unitary occurrence

For a split group acting irreducibly on a Hilbert space, the closed span of the ranges
of all bounded local intertwiners is invariant under the total group. On each range
the local factor acts through the source representation, and a commuting group
element acts by postcomposition of the intertwiner. One nonzero intertwiner makes
the closed span the whole space. This implements the isotypic restriction described
in Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed. (2015), Theorem 7.17,
printed p. 237 (PDF p. 250).

Any nonzero bounded intertwiner from another irreducible unitary representation has a
nonzero contraction with one of the intertwiner ranges by this density. The contraction
is a bounded intertwiner between the two irreducibles. Its Gram operator is scalar by
Schur's lemma (`exists_eq_scalar_of_unitary_commute`), so dividing by its operator norm
yields a linear isometry. Its closed invariant range is the whole irreducible target.
This is Folland's Theorem 3.5(b), printed p. 77 (PDF p. 90), for the contraction.
