# Enlarging the displayed places of an adelic trace

`restrictedAdelicTest` multiplies one archimedean function by the finite
product of displayed tests and the indicator for membership in the
omitted compact open subgroups. This is the form of the test used by
`IsAdelicInfiniteFactorization`.

`restrictedAdelicTest_enlarge` applies the pointwise finite product identity
`restrictedProduct_enlarge`. The enlarged test uses subgroup indicators
at the newly displayed places, so the integrated operators agree.

`trace_restrictedAdelicTest_corner` applies a supplied factorization of
the compressed trace to the enlarged test. At the added places the
indicators are the corner units and their traces are the fixed-space
dimensions. At the displayed corner places the trace is zero on a zero
fixed space and equals the given scalar on a line. The finite product
identity `restrictedTrace_cornerProduct` combines these evaluations to
give the trace in terms of the original displayed tests.

`hasSum_trace_restrictedAdelicTest_corner` applies the compression identity
to each summand. A finite set of corner places in the complement of the
exceptional set maps to a disjoint finite set of places. The terms are
zero unless the summand has a fixed line at every place in that complement.
On the subtype of such summands, the resulting series has the same sum
and each term includes the product of the chosen corner scalars.
