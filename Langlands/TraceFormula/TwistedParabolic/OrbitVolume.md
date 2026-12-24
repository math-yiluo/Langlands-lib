# Integrating the top interval of the twisted cone matrix

Fix a based action and a set $I$ of simple root orbits. Write $L_I$ for
`project` in the orbit weights outside $I$. In the relative coordinate space
$Y_I$ each remaining orbit gives one coordinate. `outsideOrbit` maps the
ordinary simple roots outside the Levi onto these remaining orbits.

`OrbitCones.orbitRootForm` repeats a vector $y$ of orbit coordinates on the
ordinary roots, forms the ordinary `splitCoordinateVector` at the Levi, and
applies one representative root of the orbit. For additive Haar measure $m$
on $Y_I$, `gammaVolume` integrates the signed product
\[
  x\longmapsto\int_{Y_I}\prod_{o\notin I}
  \big(1_{a_o(y)>0}-1_{y_o>x_o}\big)\,dm(y),
\]
where $a_o$ is `orbitRootForm`. The integral takes values in $\mathbb C$.
`gammaVolume_mem_homPol` proves homogeneous polynomiality of degree
`exponent`, the number of orbits outside the Levi.

The key identification is `splitCoordinateVector_repeatCoord`. Both the
ordinary split vector with repeated coordinates $L_I H$ and the fixed level
of $H$ belong to the same Levi coroot space. Their ordinary weight
coordinates agree by `weight_splitCoordinateVector`, `weight_fixed` and
`project_fixedLevel`. Consequently their difference vanishes by
`eq_zero_of_mem_leviCorootSpace`. This identifies the restricted root forms
at $L_I H$. Surjectivity of $L_I$ and `rootValue_orbit` then give compatibility
with every ordinary root in the orbit.

`gamma_eq_gammaProd` identifies the product at $(L_I H,L_I X)$ with the
complex cast of the actual entry `gamma` at $(H,X)$ from $I$ to the top,
including points on the walls. It uses `weightValue_top` and subtracts $X$
inside the weight test. There is exactly one factor per orbit.

The polynomiality proof applies `signedVolume_mem_homPol_of_surjective`
using `ArthurRelative.mixed_bijective`, `cone_support_bounded` and
`coneNegativeForm_neg` on the ordinary interval. This derivation preserves
the signed orbit product even when some orbits have even cardinality.
