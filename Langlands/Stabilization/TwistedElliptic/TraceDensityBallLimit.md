# A positive local Haar density

`TraceDensity.HasBallControl` collects the estimates needed to pass from
the integral inequalities in `TraceDensityBallBounds` to a limit. Its
purpose is to separate the measure argument from the differential
estimates on the group law in coordinates.

Write \(B_t\) for the ball of radius \(t\) about zero in the normed
additive group \(E\). For each \(q>1\), the condition asks for \(c>0\)
such that increasing \(t\) to \(ct\) costs at most a factor \(q\) in
additive measure \(\nu\), and \(B_{ct}\) contains a uniform neighborhood
of \(B_t\) for each \(t>0\). Near zero, \(f(x)f(y)\) must have coordinates
within distance \(c\|y\|\) of \(x\), and \(f(x)^{-1}f(y)\) must have
coordinates of norm at most \(c\,d(x,y)\).

`HasBallControl.limit` assumes that \(E\) is proper, \(\nu\) is additive
Haar measure, and \(m\) is an s-finite left Haar measure on a second
countable topological group \(G\), with Borel measurable structures.
Suppose \(f:E\to G\) is continuous and injective on a ball about zero
and carries every smaller positive-radius ball about zero to an open
set. Under the control condition the ratio
\[
 a(r)=\frac{m(f(B_r))}{\nu(B_r)}
\]
has a finite strictly positive limit as \(r\) decreases to zero.

Compactness of closed balls and openness of the images give finiteness
and positivity at small radii. Fix \(q\) and choose \(s>0\) so that
\(s/c,s,cs\) all lie within the chart and the displacement estimates.
For sufficiently small \(r>0\), the thickening condition lets us use
`ball_lower` on \(B_s\) with outer domain \(B_{cs}\) and radius \(r/c\).
For `ball_upper` we use the same \(B_s\), inner domain \(B_{s/c}\) and
radius \(cr\). The two displacement bounds give the requisite inclusions.
Applying the measure bound on the radii twice to each inequality yields
\[
 a(r)\le q^2 a(s),\qquad a(s)\le q^2 a(r).
\]
For \(q=\exp(\varepsilon/5)\), the logarithms therefore eventually lie
in an interval of length \(4\varepsilon/5\). Completeness of the real
line gives a limit for the logarithms. Exponentiating proves the claim.
