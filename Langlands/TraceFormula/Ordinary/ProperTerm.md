# Ordinary proper terms at parameter zero

For the regular Weyl terms in Arthur, *The invariant trace formula II.
Global theory*, JAMS 1 (1988), §4, pp. 516–517, (4.3), one uses the
standard intertwiner at zero after transport of the inducing data.
This module specializes the construction in
`TwistedDiscrete.ProperLevi.RealizedStandardTerms` to the identity
automorphism and point, and the trivial two characters.

Given geometric presentations `C`, `AtZero` records the right actions,
the unitary transfer from $P$ to the transported parabolic $Q$, and the
unitary intertwiner from $Q$ back to $P$ satisfying `IsStandardAtZero`.
`AtZero.nonempty` and `AtZero.ofGeometry` extract these choices **assuming**
`RealizedStandardTermsStatement`. The simultaneous statement gives the
standard property for every selection, so it suffices to specialize it
at the empty selection. This construction neither proves that statement
nor classifies the rational Levi subgroups.

For each regular class $i$, `properTerm` acts on the completed induced
space of the original parabolic. The representation is right translation
restricted to $G(\mathbb A)^1$, and the commuting unitary is $I_i T_i$
with $T_i$ the transfer and $I_i$ the standard intertwiner. Commutation
follows from twisted covariance with the ordinary parameters. The theorem
`operator_apply` gives the integral of $f(g)\rho_P(g) I_i T_i x$ for a
compactly supported continuous test $f$. The full adelic assembly `full`
retains both spaces and the same two operators for spectral selection.

An element central in the adelic group and belonging to the rational
Levi subgroup acts trivially. On the dense space of realized forms,
right translation by this element equals left translation, which fixes
the function. Injective evaluation gives equality on forms, and continuity
extends it to the Hilbert space. This is `central_rational`.
