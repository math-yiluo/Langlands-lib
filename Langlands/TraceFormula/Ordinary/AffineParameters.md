# Affine parameter maps at fixed radius

Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40
and 45–46, fixes the norm of the imaginary infinitesimal character and
compares inducing families away from exceptional sets in (3.11)–(3.12).
This module isolates a finite-dimensional criterion for possible twists
and for intersections of their parameter images.

`OutsideData.AffineParameters` uses a measurable parameter on target
classes with values in a real normed space. For each source Levi and
discrete class there are finitely many injective affine maps from the
Euclidean relative twist space into that space. Each constituent must
have the parameter given by one of these maps at its inducing twist.
The intended maps express translation of an imaginary infinitesimal
character followed by a choice of Weyl representative. The hypotheses
allow the choice to vary. `Radial` separately requires that the squared
norm in each chart be the sum of the squared radius and the squared
norm of the relative parameter.

`recover` inverts a chart on its image and returns the neutral twist
elsewhere. With finite-dimensional Borel target the injective continuous
chart is a measurable embedding. These inverses give finitely many
possible twists for each fixed source class and target class. Cycling
through the finite list gives `TwistLists` when the forward constituent
multiplicity is jointly measurable.

The inverse image under one chart of the range of another is an affine
subspace. If proper, it is Haar null. Transferring this statement to the
twist axis and taking a countable intersection over the source data
gives `ae_inclusion`. On the generic singleton branch, all other
occurrences thus admit charts whose images contain the whole image of
the first chart. With `Radial`, the image of zero has the minimum
possible norm, attained only at zero in the other chart. This proves
`ae_occurrence`, including equality of the two origins.

The criterion requires a realization of these parameter maps on the
inducing families. It does not identify the remaining occurrences with
Weyl cosets or compare their discrete and outside factors.
