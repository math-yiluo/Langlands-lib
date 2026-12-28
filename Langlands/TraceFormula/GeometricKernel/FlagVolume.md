# The covolume factor for a regular flag weight

Let $C$ be the norm-one twisted centralizer of a regular rational point,
$\Delta$ its rational subgroup and $N$ the [common kernel](FlagAnnihilator.md)
of the incident flag heights. The quotient $N\backslash C$ records the
height classes. Indeed all the shifts are additive and their common
kernel is exactly $N$.

Given the orbital measures $M$ of [FlagOrbital](FlagOrbital.md),
`Ordinary.Truncation.Data.FlagMeasures` supplies a measure on $N$ and
compatible quotient measures on $N\backslash C$ and $\Delta\backslash N$.
Compatibility uses the given measure $M$ on $C$ and counting on $\Delta$.
`exists_flagMeasures` proves existence for every $M$. Commutativity gives
two-sided invariance of the Haar measures on the centralizer and the
closed subgroup. The rational subgroup is discrete. The quotient measure
existence theorem then applies twice.

Write $\kappa$ for the resulting mass of $\Delta\backslash N$.
`FlagMeasures.period_fin` and `FlagMeasures.covolume_pos` give finiteness
and strict positivity, using [FlagRegion](FlagRegion.md) for compactness.

If the continuous circle character $\omega$ kills $N$, then
`FlagMeasures.integral_heightDensity` gives
$$
  \int_{\Delta\backslash C}\omega(c)W_p(s,cx)\,dc
  =\kappa\int_{N\backslash C}\omega(c)W_p(s,cx)\,d\dot c .
$$
Here $W_p$ is the signed [flag weight](FlagWeight.md). The two densities
are integrable simultaneously. In fact `heightDensity_invariant` follows
from commutativity and invariance of the flag sum under the kernel.
The formula is an application of
`QuotientIntegration.IsCompatible.integral_descend_stages` to this
measurable invariant function. It holds at every parameter for the
totalized integrals. The integrability theorem for deep parameters in
[RegularFlagOrbital](RegularFlagOrbital.md) therefore transfers to the
height quotient.
