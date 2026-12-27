# Vanishing of a period on the norm-one quotient

`Adelic.normOnePeriod` sums a function over the left cosets of an ordinary
standard rational parabolic in the rational group, then evaluates at the
chosen representative of a point of the norm-one rational quotient. It uses
the same representative convention as the expansion in `KernelFamily`.

`integral_normOnePeriod_zero` applies to a measurable function invariant
under the rational parabolic. Suppose a set meets each parabolic orbit on
which the function is nonzero. Assume that on its norm-one points the
function times every nonnegative integral power of the adelic height is
bounded, for each positive-dimensional closed matrix embedding. If the
radical constant term vanishes on the norm-one group, the sum is integrable
on the quotient and its integral vanishes.

The proof specializes `integrable_periodize_normOne_and_integral_eq_zero`
from `ArthurNormOneParabolicPairing`. The standard radical has compact
rational quotient and lies inside the norm-one group. The rational parabolic
normalizes both the radical and its lattice. Choose a closed matrix embedding
and the height exponent supplied by `cosetBound_enorm`. In each active coset
move the representative into the given set by a rational parabolic element.
Invariance preserves the value and rational translation preserves the
norm-one condition. The resulting absolute bound gives the hypothesis for
unfolding and averaging on the quotient. This permits application to signed
relative sums before integration of their separate entries.
