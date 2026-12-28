# The endpoint of a corresponding adelic coset

`rationalCosetEndpoint` proves `RationalCosetEndpointStatement`, the
endpoint comparison in the rational case of Labesse, *Stable twisted
trace formula, elliptic terms*, IV.2 and V.3.

Write \(W\) for the constant image of the translating point \(w\).
By `rationalBasePoint`, \(W\) is a transporter to the adelic point of
\(p\). For a point \(x\) corresponding to the coset \(c\), split \(x\)
over an fppf cover \(v\) of the geometric adeles using `local_factors`.
Surjectivity of the geometric chart then gives
\[
  v^*x=z\,v^*W\,j(\psi_v(y)).
\]
Here \(z\) lies in the central torus of the enlargement, hence in the
enlarged stable group. The correspondence therefore makes \(y\) a local
section of \(c\).

If \(\delta\) is an endpoint, apply the chart to
\(\delta=y^{-1}p\theta(y)\) on this cover. The twist formula and the
origin in \(\phi\) give
\(\phi(\delta)=\psi_v(y)^{-1}\phi(p)\theta^*(\psi_v(y))\).
The factors involving \(y\) cancel in the transporter equation for
\(x\). The remaining central factor cancels because the enlarged twist
fixes it. The equation for \(W\) and cancellation of the cover give
the first transporter condition.

For the second condition write \(d(t)=t\,j(u_\sigma)\sigma(t)^{-1}\)
for fixed \(\sigma\), with diagonal embeddings understood. The maps
\(v\) and \(v\sigma\) induce the same map to the adeles. Thus the same
\(y\) is a section for both. The Galois formula for the chart gives
\[
 v^*(d(W)^{-1}d(x))
   =z\,(v\sigma)^*W\,j(\psi_{v\sigma}(y))\,((v\sigma)^*x)^{-1}.
\]
The right side belongs to the enlarged stable group by correspondence
at \(v\sigma\). Membership descends along the cover. Consequently the
central cochain in the transporter for \(W\) works for \(x\) as well.
The remaining stable factor lifts by a fixed inverse on the image.
Local constancy follows from that of the cochains and of the orbit of
\(x\), proved in `EnlargementContinuity`.

Conversely `existsUnique_endpoint` gives an endpoint. Its transporter
equation and the given transporter equation agree at \(x\). Cancellation,
injectivity of \(j\) and injectivity of the adelic chart identify the
given adelic point with that endpoint.
