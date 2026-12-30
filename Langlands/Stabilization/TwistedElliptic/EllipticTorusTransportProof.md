# An elliptic torus for the geometric twisted class

`ellipticTorusTransport` proves `EllipticTorusTransportStatement`.
Write \(q\) for the special point and \(I\) for its stable model. The
special pair witnessing specialness shows that \(q\) is semi-special.

Use `numberFieldAnisotropicMaximalTorus` to choose an anisotropic maximal
torus \(S\) on the simply connected derived cover of \(I^\circ\) supplied
by the resolution. The lemma `StableModel.central_of_commuting_anisotropic`
shows that rational cocharacters of \(I\) commuting with the image of
\(S\) are central in the ambient group.

Indeed, factor such a cocharacter through \(I^\circ\) by connectedness.
Since the inclusion in the ambient group is a monomorphism, the
cocharacter still commutes with the image of \(S\) in \(I^\circ\).
Apply `TorusResolution.central_of_commuting_cover_torus` to see that it
is central in \(I^\circ\). Its closed centralizer contains both
\(I^\circ\) and the central part of \(I\) in the ambient group, so it
contains \(I\) by `stableModelGeneration`. The cocharacter therefore
factors through the split component of \(I\), which ellipticity places
in the ambient centre.

By `preservedAmbientTorus`,
the composite from \(S\) to the ambient group factors through an ambient
maximal torus defined over the base. Its geometric image \(A\) is the
torus of a pair preserved by \(q\theta\).

Galois invariance of \(A\) follows by evaluating the rational inclusion
and applying the inverse Galois element for the reverse implication.
Apply `admissibleTorusTransport` with `fixedWeyl`. This gives \(Y,d\)
with \(d^{-1}q\theta(d)\) and all \(d^{-1}\sigma(d)\) in the image \(B\)
of \(Y\) and with \(dBd^{-1}=A\). The factorization through \(A\) puts
the conjugated image of \(S\) in \(B\), so `endoscopicTorusEllipticity`
applies using the cocharacter property above. It proves \(Y\) elliptic.
Conjugating the discrepancies back gives
\(\sigma(d)d^{-1}\in A\subseteq J_q\).

If \(I_q\) is commutative, each of its elements belongs to \(J_q\) and
centralizes \(I_q\), hence belongs to the centre of \(J_q\) by
`specialCentre`. Thus the discrepancies on the \(q\) side act trivially
on \(I_q\). Taking the identity as witness for each inner action,
`specialToralTransport` gives the identification.
