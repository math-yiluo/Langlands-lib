# Comparison of two modified diagonals

`Adelic.normOneFamily` evaluates `familyDiagonal` on representatives of
the rational quotient of the norm-one subgroup. The construction allows
a different continuous kernel at each twisted parabolic.

`integral_sub_normOneFamily` gives a criterion for the difference of two
such functions to be integrable with integral zero. Assume the common
Siegel covering and relative partition, and rational parabolic invariance
of each diagonal entry. The chamber threshold is independent of both
families. At a parameter satisfying the threshold the criterion requires

* rapid decrease of the difference of the two signed relative sums on
  each truncated Siegel set inside the norm-one group, and
* existence and equality of the radical constant terms of the relative
  sums multiplied by their common projected Siegel indicator, whenever
  that indicator is radical-invariant.

The proof takes the maximum of the thresholds from `familyExpansion` and
`siegelIndicator_radical`. The latter also gives measurability of the
indicator. Measurability of the signed sum follows by multiplying the
ordinary relative and twisted dual chamber cutoffs by the diagonal entries.
Each active orbit has a representative in the truncated Siegel set, where
the indicator is one. Hence `integral_normOnePeriod_zero` applies to each
relative difference. The rational sums have finite support at every point,
so subtraction commutes with them. The full difference is a finite sum of
integrable functions of integral zero. This construction allows comparison
before any separate assertion of absolute convergence for either diagonal.
