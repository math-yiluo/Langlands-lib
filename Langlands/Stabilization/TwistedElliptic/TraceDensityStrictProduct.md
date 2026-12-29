# From the derivative of multiplication to ball control

`TraceDensity.HasStrictProduct K f` expresses a local coordinate condition
for a map \(f:E\to G\). Here \(E\) is a normed space over the nontrivially
normed field \(K\). The map sends zero to the identity, is continuous
there, is injective on some ball about zero, and sends each positive
radius ball about zero to a neighborhood of the identity. A coordinate
product \(p\) must send \((0,0)\) to zero, satisfy
\(f(p(x,y))=f(x)f(y)\) near \((0,0)\), and have strict derivative
\((u,v)\mapsto u+v\) there.

The two theorems derive `HasBallControl` from this condition in a
topological group. The argument is a local estimate designed for the
small-ball limit in `TraceDensityBallLimit`.

First compare \(p(x,y)\) and \(p(x,0)\). On a sufficiently small ball
the latter equals \(x\) by injectivity. Strict differentiability gives
\[
 \|p(x,y)-x-y\|\le\varepsilon\|y\|
\]
for any prescribed positive \(\varepsilon\). If the norms of \(p(x,y)-x\)
and \(y\) consequently bound each other up to a factor \(c\), this gives
the required forward displacement bound. For division, shrink the ball
again so that \(f(x)^{-1}f(y)=f(z)\) with \(z\) in the preceding ball.
This uses continuity and the neighborhood condition on the images.
Injectivity gives \(p(x,z)=y\), so the reverse bound gives
\(\|z\|\le c\,d(x,y)\).

* `HasStrictProduct.ultrametric` takes \(\varepsilon=1/2\). The strong
  triangle inequality gives equality of the norms, and balls are closed
  under displacements smaller than their radius. Thus \(c=1\) works for
  any measure.
* `HasStrictProduct.archimedean` assumes \(E\) also has a finite dimensional
  real normed space structure and uses a Borel additive Haar measure.
  Given \(q>1\), choose \(c>1\) with \(c^{\dim_{\mathbb R} E}<q\).
  The Haar scaling formula gives the measure bound, and the ordinary
  triangle inequality allows a thickening of radius \((c-1)t\) for a
  ball of radius \(t\). Taking \(\varepsilon=(c-1)/c\) gives both
  displacement bounds by the reverse triangle inequality.
