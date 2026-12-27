# Integral comparison on regular classes

Fix the truncation data and a based twist preserving the standard pair
and transporting the parabolic data. For a strongly regular rational
point, `Data.regularDifference` subtracts the auxiliary rational diagonal
of `RationalDiagonal` from the usual modified diagonal on its coarse class.
Both use the same central average and the same canonical quotient by the
rational points and positive split centre.

`Data.integrated_regular` gives a common chamber threshold for all such
points, all continuous circle characters trivial on the rational group and
positive split centre, and all adelic tests. Above this threshold the
difference is integrable with integral zero. The auxiliary diagonal is
integrable and its `rationalIntegral` equals `Data.integrated`.

The analytic estimate `relativeDifference_decay` works for every coarse
class. On each truncated Siegel set use `relativeDecay` for the original
relative sum. The other sum vanishes outside the compact set supplied by
`rationalRelativeKernel_compact` on norm-one points. On this compact set,
`familyRelative_compact_bound` majorizes the sum by the sum of norms of
its continuous diagonal entries, since the relative coefficients have
norm at most one. Multiplication by a fixed power of the continuous height
preserves boundedness there.

On a regular class `constantTerm_siegelRelative_regular` supplies the
remaining equality of lower radical averages. Apply
`integral_sub_normOneFamily` and transport the result by the
measure-preserving homeomorphism from the norm-one quotient. Absolute
integrability of the original diagonal, from `integrated_polynomial`, then
gives the assertion for the other diagonal by subtraction.

This is an internal comparison for the periodization in `RegularKernel`.
The equality concerns integrals and gives no identification of individual
kernel values or of the auxiliary expression with a fine orbital expansion.
