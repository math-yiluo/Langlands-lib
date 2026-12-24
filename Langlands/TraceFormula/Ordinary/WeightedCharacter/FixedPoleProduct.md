# Ambient invariance of the pole product

Let \(f:H\to G\) be a morphism of affine group schemes locally of
finite type over a nonarchimedean local field. Write \(\Lambda_H\)
and \(\Lambda_G\) for the images of the rational character valuations
and \(f_*\) for `rationalValuationImageMap`. Regard an unramified
character \(z\) of \(H\) as a character of \(\Lambda_H\).

For a list of `RationalUnitaryBasisPole` data write
\[
 q(z)=\prod_r (z(b_r)-a_r)^{m_r}.
\]
Here \(b_r\) is the first vector of the integral basis supplied with
the factor, \(a_r\) lies on the unit circle and \(m_r\) is a natural
number. This is `rationalUnitaryPoleProduct` in the regular algebra.

`FixedPoleProductStatement` assumes that for some unitary unramified
character \(y\) of \(H\) one has \(q((f^*x)y)\ne0\) for every
unitary unramified character \(x\) of \(G\). Then \(f_*b_r\) is the
identity of the multiplicatively written valuation image whenever
\(m_r\ne0\). In particular
\[
 q((f^*x)z)=q(z)
\]
for **all** unramified characters \(x,z\) of \(G,H\) respectively.

This is an elementary observation about the basis factors used in
`RationalUnitaryOperatorCancellation`. When \(H\) is a Levi, it
isolates the effect of ambient twists on a common pole clearing.
The motivation is the reduction to root coordinates in Arthur,
*Intertwining operators and residues I. Weighted characters* (1989),
§2, pp. 28–29. The result does not identify the remaining directions
with individual roots.
