# The obstruction to identification after torus translation

Work over a number field with special data \(X\) at \(q\), an endoscopic
torus \(Y\) of geometric image \(B\), and a geometric point \(d\) such that
\(r=d^{-1}q\theta(d)\in B\) and \(u_\sigma=d^{-1}\sigma(d)\in B\) for every
Galois element. For any \(t\in B\), `ToralIdentificationCriterionStatement`
asserts that \(dt\) identifies \(q\) with its twisted transform by \(dt\)
if and only if
\[
   u_\sigma\,\sigma(t)t^{-1}\in (B\cap I_r) Z(J_r)
   \quad\text{for every }\sigma .
\]
The group \(I_r\) and the centre on the right refer to the original
transform \(r\), before changing the transporter. The criterion is
pointwise in \(t\) and makes no assertion that such a \(t\) exists.

This is an internal criterion for the elliptic representative problem in
`EndoscopicPairStatement`. The adjusted discrepancy is the conjugate by
\(d^{-1}\) of \(\sigma(dt)(dt)^{-1}\). By specialness of the two pairs
in an identification this latter element acts by an inner automorphism of
\(I_q\), and `SpecialToralTransportStatement` supplies the converse.
The relation between the stable centralizer and the auxiliary group in
`SpecialCentreStatement` turns innerness on \(I_r\) into the displayed
factorization. Both factors lie in \(B\) because points centralizing
\(I_r\) lie in every admissible torus containing \(r\).
