# Finite profiles for the ordinary GL₂ exchange

`MeasuredGLTwo.standardCompacts` pairs the standard orthogonal compact
at infinity with the integral compact at finite places for GL₂ over ℚ.
`compact_eq` identifies the first factor with the inverse image of the
compact in the Borel induction data under inclusion of the infinite
points. The choice of finite compact can vary in the results below.

`AtZero.proper_finiteProfiles` concerns any proper term over ℚ whose
Levi is a split torus. Assume the infinite test compact is the inverse
image of the inducing compact. For any spectral selection, any open
level inside the finite test compact, and any finite-dimensional space
of compact coefficients, the corresponding selected profile space is
finite-dimensional.

The proof compares the action pulled back along the canonical norm-one
projection with the full induced action twisted by the trivial character.
They agree by `AtZero.action` and `normOneInduced_projection`. The level
is compact since it is closed in the finite compact. Thus
`SectionProfiles.finite_torus` applies before spectral selection. Taking
the intersection with the selected span preserves finite dimension.

For the measured rational GL₂ data, `MeasuredGLTwo.proper_finiteProfiles`
uses `index_eq` to reduce to the exchange and `isSplitTorus` to identify
its Levi. These results use the family, Levi height action and coefficient
statements as hypotheses, together with a choice of height coordinates
and archimedean Cartan frame.

For a discrete component with these data and this infinite compact,
`finiteProfiles_of_main` reduces finite profiles at radius \(t\) to
the same condition on the main term. Under that condition,
`discreteAt_of_main` expresses the distribution as the projected main
trace plus one quarter of the projected exchange trace. The formula
holds for every norm-one lift whose projection is the extended test.
The proof obtains the estimates on the lifts from finite profiles and
applies `discreteAt_lift`.
