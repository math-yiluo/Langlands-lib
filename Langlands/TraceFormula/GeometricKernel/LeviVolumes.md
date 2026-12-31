# The regular orbital integral with signed Levi cell volumes

For a regular twisted rational point, `FlagMeasures.leviVolumes` sums
the volumes of the cells of `leviCuts` with the nonzero integer
coefficients `leviCellCoefficient`. The measure on the real parameter
space is `parameterMeasure`, transported from the quotient of the
norm-one centralizer by its height kernel. The cuts and the measure
are independent of the torus section, hence so is their volume sum.

`eventually_heightWeight_eq_leviVolumes` proves that sufficiently deep
in the truncation chamber this sum equals the height weight for the
trivial character. The depth is uniform in the regular element, measure
data, model, section and norm-one argument. For each argument,
`parameterDensity_compact_bound` gives compact containment of the
support. The pointwise identity `parameterDensity_one_eq_leviCells`
then allows `AffineCuts.integral_eq_volumeSum` to integrate after
cancellation. `FlagMeasures.heightWeight_eq_integral` identifies the
result with the quotient integral.

Under `SplitRegular` and the transport and pair preservation hypotheses,
`integrated_regularLeviOrbital` gives absolute convergence and equality
with the integrated regular class for sufficiently deep parameters,
for `tests F G` and continuous circle characters trivial on the rational
group and the canonical positive centre. The integrand is zero for a
character nontrivial on the full twisted centralizer. Otherwise it
multiplies the signed cell volume at the norm-one orbit coordinate
by the character and the fixed central average at the twisted
conjugate. The Jacobian and centralizer covolume are outside the
full quotient integral. The proof substitutes the volume identity
in `integrated_regularFullOrbital` at the maximum of the two depth
thresholds. `FlagMeasures.leviOrbital_continues` transfers polynomial
continuation with degree bound the number of simple root orbits.

This calculation of the regular weight uses rational Levi classes and
signed volumes of convex cells. It does not identify the result with
the volume of a single convex hull of Weyl translates.
