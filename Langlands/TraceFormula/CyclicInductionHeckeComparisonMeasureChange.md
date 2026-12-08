# Changing the Haar measures in the cuspidal Hecke comparison

`CyclicInductionHeckeComparisonMeasureChangeStatement` transports
`HasCyclicInductionCuspidalHeckeComparisonAt` between any two choices
of lower and upper Haar measures at the place of comparison. The
number fields and representation spaces retain their independent
universes. The determinant character, restriction basis, and
transfer scalar are the same in both comparisons.

The new lower and upper measures are positive scalar multiples of
the original measures. Multiply each test by the scalar on its own
side. `areKappaMatching_of_smul_measures` gives a matching pair for
the original measures, and each scaled test still has the required
regular elliptic support. Apply the original comparison to this
pair, using the same spectral labels and Hecke characters. Linearity
of the trace distributions and their scaling with Haar measure
identify the values on the scaled tests with the values on the
original tests for the new measures. This gives the new summation
identities and the two local fibre formulas.

The construction uses the normalized orbital-integral matching of
Henniart–Herb, *Automorphic Induction for GL(n)* (1995), §3.6, and the
linearity of the local traces in the comparison of §8. The result
allows the Hecke comparison to be constructed with a single pair of
local Haar normalizations.
