# Twisted orbital integration with a fixed direct factor

Let `D : A × Y ≃ₜ* X` identify the ambient twist with the identity on `A`
and `θ` on `Y`. At the point `D (1, δ)`, the full twisted centralizer is
the image of `A × twistedCentralizer θ δ`. `fullFactorOrbitQuotient`
identifies its quotient with the quotient of `Y` by the smaller
centralizer. The integral on the full quotient is the integral of the
function restricted to `D (1, ·)` on the smaller quotient.
`isCompatible_fullFactor` proves that this identification transports
compatibility when the ambient and centralizer measures both have the
same factor `αA` on `A`.

`twistedOrbitalIntegral_average_fullFactor` interchanges the quotient
integral and the integral over `A`. For a closed twisted orbit, the orbit
map on the quotient is a closed embedding. Its product with the identity
on `A`, followed by `D`, pulls a continuous compactly supported test back
to a continuous compactly supported function. The supplied local
finiteness and sigma-finiteness give the integrability needed for Fubini.
The lemmas apply to the positive factor of the central decomposition of
adelic groups. [Quotient product factor](../Analysis/Local/QuotientProductFactor.md)
[Closed orbit embedding](TwistedOrbitClosedEmbedding.md)
