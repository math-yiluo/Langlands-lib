# Geometric transport of elliptic special points

Let \(X\) be special data for a twisted inner form over a number field,
and let \(q\) be its point in the quasi-split chart. Suppose \(X\) is
elliptic, meaning that the descended stable centralizer and the ambient
twisted group have the same split component in the sense of
`StableModel.Elliptic`.

`EllipticTorusTransportStatement` asks for an elliptic endoscopic torus
\(Y\) and an ambient geometric point \(d\). With \(B\) the geometric image
of the full torus of \(Y\), they must satisfy
\[
 d^{-1}q\theta(d)\in B,\qquad
 d^{-1}\sigma(d)\in B,\qquad
 \sigma(d)d^{-1}\in J_q
\]
for all Galois elements. Ellipticity of \(Y\) means that `Y.Usc` is
anisotropic. If the geometric stable centralizer \(I_q\) is commutative,
the same \(d\) must also identify \(q\) with the displayed representative
in the sense of `TwistedInnerForm.Identifies`.

This is an internal part of the elliptic representative assertion of
`EndoscopicPairStatement`. The geometric conditions arise by choosing
an anisotropic maximal torus on the simply connected derived cover of
the neutral stable centralizer, extending it to a preserved ambient
torus, and transporting to an admissible torus. The commutative case
uses `SpecialCentreStatement` to put \(I_q\) in the centre of \(J_q\).
For a general \(I_q\) the conclusion here only locates the discrepancies.
Membership in \(J_q\) alone does not assert that their action on \(I_q\)
is inner.
