# Reduction of the cyclic induction trace identity to the split centre

`CyclicRegularInductionAtNonsplitPlacesSplitCentreTraceIdentityStatement` is the
split-centre form of `CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement`.
It assumes that the inducing cuspidal realization acts trivially on the positive
split centre. It has the same three local premises, the same hypotheses at the
two distinct finite places, and the same four independent universes. Its
conclusion `HasCyclicInductionTraceIdentityAt` expresses the comparison at the
second place with the lower components read at rank `(m + 1) * l`.

The formulation comes from the positive split-centre normalization in the
simple trace formula underlying Henniart–Herb, §7.7 and §§8.10–8.13. The norm
twist used to pass between the two formulations is the determinant-character
compatibility of their Proposition 4.5(b). This module gives the implication
from the split-centre identity to the unitary-central-character identity.

## Proof

`HasCyclicInductionTraceIdentityAt.of_heckeDeterminantTwist` starts with a local
identity for the upper cuspidal representation twisted by the pullback of a
Hecke character `χ` along the idele-class norm, evaluated on determinants. Twist
each lower cuspidal realization and its presentation by `χ⁻¹` on determinants.
`weakInductionNormTwist` gives weak induction from the original upper
realization because the norm pullback commutes with inversion.

At the second place, rank reindexing preserves determinants. The finite
components of the Hecke determinant characters have open kernels, so the local
twists preserve admissibility. Each lower intertwiner remains an intertwiner
under the scalar twist and is conjugated by the equivalence with the actual
local component of the untwisted presentation. Upstairs, the finite component
of the idele-class norm pullback is given by the completed field norm. That
norm is invariant under every power of the completed automorphism, so every
summand uses the same upper character.

To apply the given identity, multiply the lower test by the finite component
of `χ⁻¹` on determinants and the upper test by its pullback along the local norm
on determinants. Both products are Schwartz–Bruhat functions with the required
support conditions. `AreKappaMatching.mul_det` preserves their matching.
Transport the lower traces by the local equivalences and move each determinant
character between the representation and the test function. In each upper
trace the two inverse weights cancel pointwise. This keeps the parameters of
matching, the Haar measures, the coefficients, and the nonzero scalar of the
given identity.

`cyclicRegularInductionTraceIdentity_of_splitCentre` applies
`cuspidalUnitaryNormPowerTwist` to the upper cuspidal realization. The resulting
norm power upstairs is the pullback of the same norm power downstairs by
compatibility of normalized idelic absolute values with the idele norm.
Arithmetic transport commutes with the norm power, and twisting preserves
supercuspidality at the first place and irreducibility and admissibility at the
second. Any equivalence between the twisted local classes at the first place
can be twisted back by the inverse, so the required class inequalities
persist. Apply the split-centre comparison to these presentations, then use
the local untwisting theorem.

## Reference

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Mathematical Journal 78 (1995), 131–192,
Proposition 4.5(b), §7.7, and §§8.10–8.13.
