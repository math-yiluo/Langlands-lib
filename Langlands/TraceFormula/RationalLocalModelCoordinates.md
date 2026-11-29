# Local group coordinates at rational norm-one points

The ordinary local points and the Weil restriction local points have matrix
coordinates over the completion and the completed tensor algebra,
respectively. `ordinaryLocalModelCoordinates` and
`twistedLocalModelCoordinates` compose those coordinates with the entrywise
isomorphisms of two supplied homeomorphic coefficient rings.

`RationalLocalModelCoordinatesStatement` assumes that the upper coefficient
isomorphism intertwines the local Galois action and the action on the
supplied algebra. The inverse matrix coordinates then transport the identity
and entrywise twists to the two group-scheme actions. At rational matrices,
their values on the completed entries are the finite projections of the
corresponding rational norm-one adelic points.

The proof composes `localPointsEquiv_twist` with
`generalLinearRingEquiv_entrywiseAut` and uses `placeOne_apply` in the ordinary
group. For rational matrices it uses `localGLEquiv_atPlace_rational` and
`localPointsEquiv_atPlace_rational`, since the finite projection of a rational
norm-one point is its adelic localization.
