# Weighted norm-one orbital factorization

For a character `ω` trivial on the centralizer of `δ`, the function
`weightTransfer` assigns `ω(x) f(x⁻¹ δ x)` to a point of the orbit. This value
is independent of the conjugator. The ordinary orbital integral of that
function is the weighted orbital integral of `f`, which transfers the
measure-independence of nonvanishing from the ordinary orbital integral.
Positivity of the real part of the continuous weighted orbit function on
an open set gives a sufficient criterion for nonvanishing.

`weightedNormOneFinitePlaceOrbital` uses the separation of one finite place in
`NormOneThreePlaceOrbital`. The character and the quotient measures factor
under the splitting, so Fubini gives a local weighted orbital integral
times an exterior integral. Applying this identity at two distinct places
gives `weightedTwoPlaceTensor_orbitalIntegral_ne_zero`. One can replace both
finite factors of a test with nonzero orbital integral by factors with nonzero
local weighted orbital integrals while keeping its exterior function.
