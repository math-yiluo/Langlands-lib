# Countability of the discrete inducing classes and radii

Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40,
uses the radius of the infinitesimal character to select classes in (3.5)
and then restricts the central character. The inducing sum in (3.11),
p. 45, uses the resulting discrete data on each Levi.

For `D : DiscreteData F G`, `D.discreteRadii` consists of the radii `t`
for which some norm-one class in `D.atRadius t` has nonzero `D.aDisc`.
It is independent of a test, a central character and a compact level.
The definition allows for cancellation between Weyl terms. The results
below concern countability and make no assertion of local finiteness.

`countable_aDisc` first bounds the support by the union of the images of
the isotypic parts for the main term and the finitely many proper terms.
The main term acts on the canonical automorphic L² space, separable by
second countability of the quotient and finite volume. For a proper term
the Hilbert space is a closed subspace of L² on the compact group times
the rational Levi quotient with the weighted restriction measure. Its
underlying measurable space is countably generated and the measure is
s-finite, so this Hilbert space is separable too. In both cases the
countability theorem `CanonicalSelectedFourier.countable_isotypicParts`
applies directly to the action restricted to the norm-one group.

`radiusSet_unique` gives at most one radius per class. A countable union
therefore gives `countable_discreteRadii`. At a radius outside that set
there are no unrestricted inducing labels. `discreteAt_zero` uses the
discrete expansion on an estimated lift to deduce vanishing there.

Taking subsets gives countability before and after central projection
and on the outside spherical classes. The local discrete set is an image
of the spherical classes. `GlobalLabels.countable` and `countable_fibre`
apply the same argument on every Levi, including the fibres of the local
class map that enter the outside sums.
