# Subseries of the geometric class expansion

This construction groups the integrated terms of `FixedExpansion` by any
set of rational classes. `classSubsum` sums the selected terms and
`classVariation` sums their norms. The latter takes norms after integration
and before summation. Both use the class index itself, so choices of
representatives introduce no multiplicity.

For a fixed compact support, `uniform_class_support` supplies one finite
set of classes for **all** truncation parameters and all continuous circle
characters trivial on the rational subgroup and the canonical split centre.
The Siegel covering and the deep chamber convergence theorem give the
same exceptional set for every such character. Outside it the class kernel
vanishes sufficiently deep. The zero polynomial therefore continues its
integral, and uniqueness of continuation gives vanishing everywhere.

Both sums reduce to the corresponding filtered finite sums on this set.
This gives absolute convergence, the triangle bound and the decomposition
of the total integral into a subsum and its complement. Summing the class
polynomials preserves the degree bound given by the number of orbits on
the simple roots. `classFunctional` packages linearity in the test at a
fixed parameter by applying additivity of the summable series and the
individual integral functionals.
