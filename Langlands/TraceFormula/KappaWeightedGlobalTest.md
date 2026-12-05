# Detection by a weighted global test on the general linear group

`weightedGlobalDetection_false` implements the single rational orbit argument of
Deligne–Kazhdan–Vignéras, A.2.c–d, for a continuous circle-valued weight on the
adelic general linear group. Its inputs include a rational point regular
elliptic at a third finite place, nonzero weighted orbital integrals at the
first two places, and vanishing constant terms for the second finite test.

The closed orbit and centralizer triviality give a neighbourhood on which a
nonnegative test positive at the point has a nonzero weighted orbital integral
after the positive central average. Archimedean kernels and basic finite
adelic neighbourhoods put a nonnegative tensor in this neighbourhood. For the
test with the specified first two factors, a compact region and
`ordinaryOrbitIsolation` give a cutoff at the third place which isolates the
given rational orbit. The nonnegative comparison test has the same exterior
factors, so `weightedTwoPlaceTensor_orbitalIntegral_ne_zero` replaces the two
comparison factors by the prescribed factors while preserving nonvanishing.

The test is a convolution of two compactly supported factors with
Hilbert–Schmidt cuspidal actions. Vanishing constant terms of the second local
factor give the radical integral hypothesis. The weighted single-orbit trace
is then nonzero. Its radical vanishing also identifies the quotient action
with the cuspidal action, where the character covariance of `weightMultiplication`
and `cuspidalCharacterTwistedTrace_eq_zero_of_local` make the same trace zero
under the local trace vanishing hypothesis.
