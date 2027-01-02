# Compact level tests and the geometric expansion

For the norm-one adelic group use the space `TwistedDiscrete.LevelTest`
with a fixed open finite level. Assume in addition that the test has
compact support. `level_mem_restrictions` realizes it as the restriction
of an adelic test using the smooth archimedean slices and the left level
condition. Compactness lets the argument work independently of the
derivative integrability estimates in the definition of `LevelTest`.

On this domain `level_chartKernel` applies the central average comparison
to the compact lift. It gives absolute summability of the rational Levi
series at each radical point, integrability of each row, summability of
the integrals of the norms, and the sum of the integrated rows.
`level_chartIntegral` gives integrability of the truncated diagonal on
the norm-one rational quotient at every parameter. Its integral is a
polynomial of degree bounded by the number of simple-root orbits and is
invariant under translation along the common kernel of the simple roots.

`chartClassSubsum` groups the contributions of any family of coarse
classes with trivial auxiliary character. The compact lift normalizes the
central average. `integrated_congr` proves independence of the lift by
matching the averages in each summand. The finite support and polynomial
identities of `ClassSubsum` give polynomiality of each such family and
the decomposition into a family and its complement at every parameter.
