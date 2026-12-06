# Spherical insertions in determinant-weighted cuspidal traces

Fix a finite level containing the ramified finite places of the determinant
character. Assume the character has trivial archimedean component and the
archimedean measure is Haar.
`GeneralLinearDeterminantSphericalExpansionStatement` uses the ordinary
integral subgroups and their volume-one measures for the finite general
linear groups. It indexes the expansion by the cuspidal summands fixed by the
character twist whose local factors have nonzero integral fixed spaces at
every place outside the level. It chooses the intertwiners, the factorization
constants and the ordinary spherical Hecke characters before specifying any
test function. Under the integrability, trace-class and cuspidal-image
hypotheses of the determinant-weighted expansion, inserting finitely many
spherical tests multiplies each term for the unit tail by the product of those
Hecke eigenvalues.

The proof uses `generalLinearDeterminantCuspidalSpectralExpansion` for the
initial sum over all fixed summands. The spherical trace product and
vanishing from `baseSpectralCharacterTwistedTrace` apply because the local
determinant character is trivial on the integral subgroup outside the fixed
level. At places outside a summand's exceptional set, the intertwiner fixes
the integral fixed line and the measure gives its subgroup mass one. Hence
the twisted unit trace there is one. A zero integral fixed space outside
the level therefore occurs within the exceptional set and forces both its
unit and spherical traces to vanish. The finite padding identity and
`paddedSphericalTraceWeights` then give the weights in the restricted sum.
This realizes the spherical variation of Henniart–Herb, *Automorphic
induction for GL(n)*, §8.10, on the determinant-weighted side.
