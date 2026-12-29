# Detecting the pinned chamber on the fixed Lie algebra

`pinnedChamber` proves `PinnedChamberStatement`. The argument uses a single
vector to test the assumed inclusion on fixed tangent vectors. The sum of
the pinned simple-root vectors is fixed because a pinning automorphism
permutes the summands. Strict dominance of the first cocharacter places all
these summands in its nonnegative weight span, which is the Lie algebra of
its dynamic parabolic. The inclusion therefore puts the sum in the
nonnegative weight span for the second cocharacter.

If a simple root paired negatively with the second cocharacter, this last
span would lie in the sum of all weight spaces except that root space.
All the other pinned vectors also belong to that sum, by injectivity of the
root indexing. Subtraction would put the omitted vector there as well.
Disjointness of a weight space from the sum of the others would force this
nonzero pinned vector to vanish. Thus every simple pairing is nonnegative,
and regularity makes each positive. Applying
`DominantMultiple.parabolic_le_of_dominant` in both directions gives the
claimed equality of parabolics.
