# Preservation of Weil cuspidal form classes under a Galois twist

`WeilCuspidalRealizationTwistInvariantStatement` concerns a cuspidal
operator realization over a number field `L` and its form classes in the
full cuspidal `L²` space of `Res_{L/K} GL₍ᵣ₊₁₎`. It uses the usual
positive split-central quotient data, parabolic dynamics and connected
reductivity, and assumes compactness of the adelic additive quotient
of `L`. The adelic automorphism from an automorphism `σ` of `L/K`
preserves the positive rational subgroup and the quotient measure.
If the realization's cuspidal class is `σ`-stable, the ambient twisting
operator sends every vector in the closure of its embedded form classes
back into that closure.

`weilCuspidalRealizationTwistInvariant` first uses
`cuspidalOperatorMultiplicityOne` to identify the actual space of
forms of the arithmetic pullback by `σ⁻¹` with that of the original
realization. The inverse twist on the quotient pulls each represented
function back by the inverse adelic automorphism. By
`generalLinearWeilAdelicTwist`, in matrix coordinates this is the
entrywise arithmetic automorphism `σ⁻¹`. The continuous form of the
arithmetically pulled back vector thus represents the same `L²` class
as the ambient twisting operator applied to the original form class.
The equality of the two actual realizations places this vector among
the original form classes. `groupSchemeCuspidalTwistEquiv` gives
continuity of the restriction to the cuspidal space, which extends
preservation from the embedded forms to their closure.

This derives the form-space assertion used for the terms of the
twisted spectral expansion in Henniart–Lemaire, *Changement de base et
induction automorphe pour GLₙ en caractéristique non nulle* (2011),
II.6.4, printed p. 120 (PDF p. 128). Here the assertion uses the
arithmetic realization and Weil comparison for number fields.
