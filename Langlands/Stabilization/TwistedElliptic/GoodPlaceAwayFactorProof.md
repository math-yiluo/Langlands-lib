# An away factor from one normalized cuspidal test

`goodPlaceAwayFactor` proves `GoodPlaceAwayFactorStatement` for a
semisimple group with a gauge level and a fixed normalized adelic test
whose integrals vanish on every two-sided translate of every proper
rational parabolic radical.

Use `FiniteCoordinate.eventually_factor` to choose the good places from
the fixed test. At such a place write $e$ for erasure and $p$ for local
evaluation. For any continuous local group identification $i$ as in the
statement, the away function $w(g)=f(e(g))$ is continuous, equals one at
the identity, and is invariant on both sides under the local inclusion
composed with $i$. Every Schwartz–Bruhat function on the indexing group
has compact support, so `replacement_compact` gives the required compact
support after pulling that function back along $i^{-1}p$ and multiplying by $w$.

For an arbitrary compact open subgroup $K$ use `replacement_test` for
$w(g)1_K(i^{-1}p(g))$. Each proper rational parabolic radical is closed
and stable under retaining the chosen coordinate by `keep_radical`.
Its `properParabolicHaarMeasure` is Haar by scaling with the nonzero finite
quotient mass normalizer. Apply `replacement_vanishes` to this measure
with the local function $1_K\circ i^{-1}$. This supplies the translated
vanishing for the new test.

Finally `semisimpleCuspidalKernel` applies with the Haar measure given by
the gauge level's covolume condition and the specified rational fundamental
domain. It gives trace class for each bounded operator realizing that
indicator kernel on the domain. The indicator here has value one on $K$.
The argument makes no further choice of local Haar measure. Comparing
the nonidentity terms for two different groups is a separate assertion.
