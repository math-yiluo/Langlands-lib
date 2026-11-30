# Replacing one finite factor in a nonzero twisted orbital integral

`LocalTwistedOrbitalNonvanishingAt` gives the compatible ambient Haar, centralizer
and quotient measures for a nonzero finite-place twisted orbital integral.
`normOneTwistedOrbital_ne_zero_of_replaceFactor` concerns tests of the form
`s(x_v) w(x)` with `w` invariant under right multiplication by the local factor.
For a twist fixing the central split torus and a point with commutative twisted
centralizer, a finite factor with nonzero local twisted orbital integral can
replace the finite factor of a test with nonzero global twisted orbital integral
of its positive average.

`normOneFinitePlaceOrbital` supplies compatible measures for which the global
integrals of both tests factor with the same exterior term. The original
nonvanishing forces that term to be nonzero. The factorization and the new
local nonvanishing then give the new global nonvanishing.
`twistedOrbitalIntegral_ne_zero_iff_of_isCompatible` transports both
nonvanishing assertions between the factored measure and the supplied measure.

`normOneTwistedOrbital_ne_zero_of_replaceTwoFactors` applies the
single-place result successively at two distinct finite places.
Insertion at one place fixes the projection at the other, so each
factorization keeps the other local factor in its invariant exterior.

The replacement argument derives from the finite-place factorization in the
global test construction in Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, proof of
Proposition 2.7, printed pp. 16–17.
