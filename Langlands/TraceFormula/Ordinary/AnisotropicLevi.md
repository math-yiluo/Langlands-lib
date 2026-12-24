# Inducing from a group anisotropic modulo its centre

`DiscreteComponent.HasAnisotropicLevis` requires the absence of proper
rational parabolic subgroup functors in each Levi group that contributes a
regular Weyl class to the proper terms. This is a condition on the
algebraic groups. It holds in particular for torus Levis over any number
field. Indeed, `noProperParabolic_of_central` uses the dynamic description
of parabolics. If each rational cocharacter is central then its centralizer
is the whole group and so is the corresponding parabolic. For a torus,
commutativity gives this centrality on all test schemes.

The spectral argument is derived from the canonical cuspidal decomposition,
`HasFiniteLevelResidual.canonicalTraceClass` and the compact-picture kernel
theorem `InducingParabolic.hasHilbertSchmidtTests_of_sections`. In the
absence of proper rational parabolics the cuspidality condition is vacuous.
Consequently the full canonical Hilbert space is discrete by
`cuspidal_le_discretePart`. Its residual part vanishes at every finite level,
which yields canonical discrete trace class. Every section in the compact
picture now belongs to the discrete spectrum, so the kernel theorem proves
`inducingTests_of_noProperParabolic` for every realized right action.

Alternatively, for a compact canonical quotient,
`discreteSpectrum_eq_top_of_compact` places each summand from
`canonicalCompactL2Decomposition` in the discrete part and uses closedness
to include every sum. `inducingTests_of_compact` then uses
`canonicalDiscreteTraceClass_of_compact` in the same kernel theorem.

The resulting Hilbert–Schmidt operators coincide with `smoothAverage`
by their integral formulas. Their compactness gives
`DiscreteComponent.CompactInducingTests` in either case.
`finiteProfiles_of_anisotropicLevis` combines this with the cocharacter
criterion. Its hypotheses still include a cocharacter basis in the real
Cartan span, maximal compactness at infinity, and canonical discrete
trace class for the ambient group.
