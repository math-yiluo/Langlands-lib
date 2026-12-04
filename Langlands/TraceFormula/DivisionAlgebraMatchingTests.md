# Matching restricted tests with spherical factors

The trace comparison in `DivisionAlgebraProductTraceComparisonStatement`
uses restricted products in matrix coordinates. `withSphericalFactors`
leaves the finite tests in a set `Ω` fixed and uses the specified spherical
Hecke functions at places outside `Ω`. `generalLinearLocalTests` pulls
these tests back along the matrix charts. `divisionLocalTests` uses the
assigned tests at the two division places and pulls the matrix tests back
at the split places. `withDistinguishedFactors` constructs the dependent
family and supplies its values at each of the three kinds of indices.

The two factorization lemmas identify the restricted
adelic test with the product in the trace comparison. In both groups the
omitted factors are the indicators of the designated compact open
subgroups, and the archimedean factor is the pullback of the common smooth
kernel.
