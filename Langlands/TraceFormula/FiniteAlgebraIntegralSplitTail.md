# Integral split levels off a finite set of places

`finiteAlgebraIntegralSplitTail` proves `FiniteAlgebraIntegralSplitTailStatement`.
The input is a finite-dimensional simple algebra over a number field and a
split matrix chart at each finite place outside a finite set `Ω`. There is a
larger finite set `S` and a family of compact open local levels. Outside `S`
the chart identifies the integral span of the fixed basis with the matrix
order. The level is the subgroup of its units in the local group. The levels
are uniformly integral, and the coordinates of each adelic point belong to
the levels at almost all places.

The coefficients of the products of basis elements and the coefficients of
the regular-trace dual basis are integral away from finitely many places.
Choose `S` to include these exceptions and `Ω`. Outside `S`,
`integralSplitChart` adjusts the original chart using the column lattice.
`integralSplitChart_mem_iff` identifies the resulting matrix order with the
integral basis coordinates. Applying this criterion to a unit and to its
inverse identifies the local level. At each place in `S` a compact open
subgroup exists by van Dantzig's theorem.

`FiniteAlgebraAdelicCoordinates.isUniformlyIntegral_of_coordinates` proves
uniform integrality using this coordinate criterion. The almost-everywhere
assertion for adelic points follows from integrality of their coordinates and
inverse coordinates. The construction uses the same order criterion as the
two-place version `exists_compatibleSplitLevels`.
