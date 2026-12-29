# Lower bounds on images of small open sets

`TraceDensity.BoundsOpenVolume f ν m b` means that for every \(q>1\)
there is a ball about zero on which every open subset \(D\) satisfies
\[
 b\,\nu(D)\le q\,m(f(D)).
\]
The definition uses the real values of the measures. The uniformity over
open subsets allows comparison on linear images of balls in different
coordinates.

`HasBallControl.boundsOpenVolume` proves this bound when \(b>0\) is
the limit of \(m(f(B_r))/\nu(B_r)\) as \(r\downarrow0\), \(f\) satisfies
`HasBallControl`, and the restriction of \(f\) to a ball about zero
is continuous, injective and open. The coordinate space is a proper
normed additive group with Borel additive Haar measure. The target is
a second countable topological group equipped with an s-finite Borel
left Haar measure.

Fix \(q>1\) and the corresponding displacement factor \(c\). Shrink
the chart ball to ensure the displacement bound holds and the image
has finite measure by compactness. If the inequality fails for an
open \(D\) in this ball, inner regularity gives a compact subset \(C\)
of measure greater than \(q\,m(f(D))/b\). Choose \(u>0\) such that the
\(u\)-neighborhood of \(C\) is contained in \(D\), and let \(U\) be
its \(u/2\)-neighborhood.

For small \(r>0\) with \(cr<u/2\), multiplication by a point of
\(f(B_r)\) on the right moves a point of \(f(U)\) by less than \(cr\)
in coordinates and stays in \(f(D)\). Thus `ball_upper` gives
\[
 m(f(B_r))\,\nu(U)\le \nu(B_{cr})\,m(f(D))
 \le q\,\nu(B_r)\,m(f(D)).
\]
Divide by \(\nu(B_r)\) and pass to the limit. The result contradicts
the choice of \(C\subseteq U\).
