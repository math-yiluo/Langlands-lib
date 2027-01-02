# Orbital data for stable classes linked to rational lifts

`CorrectedOrbitsStatement` concerns a connected reductive group over a
number field, with a twisted inner form chart and a character. Given a
[corrected lift](CorrectedEllipticStabilization.md), any rational point of
an elliptic endoscopic central form linked to the lift has
[orbital data](EndoscopicOrbital.md). This includes an adjoint chart with
elliptic unit and split regular automorphism, a resolution at that unit and
a volume with coset Tamagawa normalization.

This is the geometric assertion underlying `Corrected.Indexing.orbits`.
Indeed the definition of `Additional` supplies such a lift. Here there is
no restriction on whether the ordinary parameter is covered, or on the
choice of a system of endoscopic representatives.
