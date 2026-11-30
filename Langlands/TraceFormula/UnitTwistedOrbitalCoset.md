# Unit orbital integrals and the twisted coset condition

Let `U` be a compact open subgroup stable under a continuous twist `θ`,
let `δ ∈ U`, and let `C` be its twisted centralizer. The condition
`IsTwistedCosetCondition θ δ U` says that each conjugator taking `δ`
into `U` lies in `C U`. Under the stated Haar and compatible quotient
assumptions, this condition is equivalent to the orbital integral of
the unit indicator being `μG(U) / μC(C ∩ U)`, viewed as a complex number.

The compact open orbital-integral decomposition expresses the integral
as the sum of the masses of the contributing double cosets. The identity
coset contributes, with its positive finite mass given by
`IsCompatible.measure_compactOpenDoubleCoset`. The coset condition leaves
only that term. Conversely a positive finite value equal to its mass
forces the extended nonnegative sum to equal that mass, since the
sum would have real coercion zero if its mass were infinite. Any other contributing
coset is open and has positive mass, contradicting this equality.
[Compact open orbital integrals](CompactOpenOrbitalIntegral.md)
[Quotient masses](../Analysis/Local/QuotientMass.md)
