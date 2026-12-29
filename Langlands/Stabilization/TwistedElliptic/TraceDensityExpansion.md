# Comparing volumes after a change of coordinates

`TraceDensity.HasSmallBallExpansion T μ` holds when, for each \(q>1\),
some \(c>0\) satisfies both
\[
 \|T(y)\|\le c\|y\| \quad\text{near zero},\qquad
 \mu(B_{cr})\le q\,\mu(B_r) \quad (r>0).
\]
The measure bound uses real values. The intended map is a coordinate
transition after removing its linear part.

Suppose \(T\) fixes zero and has derivative the identity there.
In the ultrametric case the error \(T(y)-y\) eventually has norm at
most \(\|y\|\), so \(c=1\) suffices for any measure. For a finite
dimensional real normed parameter space with Borel additive Haar measure,
choose \(c>1\) with \(c^{\dim_{\mathbb R} F}<q\). The error estimate
with coefficient \(c-1\) gives the norm bound. Scaling of Haar measure
gives the second inequality.

`BoundsOpenVolume.compare` gives a one-sided comparison of coefficients.
Let \(f:E\to G\) satisfy the uniform lower volume estimate with
coefficient \(b\), parameter measure \(\nu\), and target measure \(m\).
Let \(g:F\to G\) have ball volume ratio tending to \(a\) for the same
\(m\) and an additive Haar measure \(\mu\) on a proper normed additive
group \(F\), with finite image measures for small positive radii.
Suppose \(L:F\to E\) is open, continuous at zero, fixes zero, and
\(\nu(L(B_r))=k\,\mu(B_r)\) in real values. If \(f(Lx)=g(Tx)\) near
zero and \(T\) has small ball expansion, then \(bk\le a\).

Indeed \(L(B_r)\) lies in the neighborhood of the lower estimate for
small \(r>0\), and \(f(L(B_r))\subseteq g(B_{cr})\). Using both estimates
with the same \(q\) gives
\[
 b k\le q\frac{m(g(B_{cr}))}{\mu(B_r)}
 \le q^2\frac{m(g(B_{cr}))}{\mu(B_{cr})}.
\]
Pass to the limit first in \(r\) at zero from above and then in \(q\)
at one from above.
