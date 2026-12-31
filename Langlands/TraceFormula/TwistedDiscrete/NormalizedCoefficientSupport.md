# A common compact height support for discrete coefficients

For a normalized datum $B$ and compact test $f$, `Datum.heightSupport` is the image of the topological support of $f$ under the shifted projected height $B.\mathrm{height}$. Continuity of the character logarithm and of the projection makes this a compact set.

For any matching disintegration, almost every $g$ on the zero fibre has height zero, so $g\,B.\mathrm{lift}(X)$ has height $X$. Outside `Datum.heightSupport` this point lies outside the support of $f$. Hence the split test vanishes almost everywhere on that fibre. `Slice.fibreTest_eq_zero` proves that its integrated operator vanishes on every input and remains zero after composition and compression. Consequently the main and proper components vanish there and `trace_fibreDisc_eq_zero` gives a zero virtual trace.

## Sums of coefficients

Under integrability of the trace components, `continuous_coefficient` proves continuity in $X$ by dominated convergence. The phase has norm one, so `norm_coefficient_le` bounds the absolute value by the integral of the norm of the virtual trace, independently of $X$.

Assume the positive split centre is preserved, the proper actions are trivial on the lifted fixed heights, and the main and proper selected fibre estimates hold for the given set of labels. With the finite Levi and regular-class sums, `support_coefficient_subset` applies `coefficient_eq_fibre` to put all coefficient supports in the same compact set. The joint trace bound makes the preceding dominating integrals summable over the labels. The uniform convergence theorem for series gives `coefficient_sum`, including absolute convergence at each height, uniform convergence over all heights, continuity and compact support of the sum. No countability of the label set is needed.

This argument derives the support and continuity conclusions from the normalized fibre inversion formula and the absolute trace estimate.
