# Counting the support of a level test

`SupportedLevelOrbits Λ K f` selects the double cosets in $Λ\backslash G/K$
whose chosen representative has nonzero test value. In the counting theorem,
left invariance under a closed subgroup $H$ containing $Λ$ and right invariance
under $K$ make this condition independent of the representative.

Assume the counting measure normalization for the discrete subgroup $Λ$, the
three compatible quotient measures, finite covolume in $H$, and a compact open
level $K$ of mass one. Require the right level action on $Λ\backslash G$ to
be free over the support and the measurable complex test to equal one wherever
it is nonzero. Given an equivalence from a finite type $X$ to the supported
orbits, `card_supportedLevelOrbits_eq_covolume_mul_integral` proves integrability
on $H\backslash G$ and the identity

$$
\# X = \operatorname{vol}(Λ\backslash H) \int_{H\backslash G} f.
$$

The equivalence makes the support finite.
`finsum_freeFiniteLevelOrbits_eq_covolume_mul_integral` gives the formula with
a weighted sum on the left. Restricting to the support turns this into a sum
of ones, and the equivalence identifies its cardinality. Applied to a realized
isogeny class, the geometric parametrization, finiteness and freeness remain
separate hypotheses.
