# A rank-one trace criterion on the constant term

`rankOneBoundaryProfile` evaluates the minimal constant term of an adelic
function at a norm-one Levi point and a compact point, with split coordinate
$a(t)=\omega(T_0)+t\omega(v)$. Here $\omega$ is the Arthur relative weight
for the chosen simple root. The profile includes the square root of the
rank-one density at $a(t)$.

`HasRankOneHeightEquation` combines three hypotheses for a function $f$.

* Each normalized section of its constant term on this line is automorphic.
* For each adelic point the inducing elliptic operator applied to the resulting
  section $u(t)$ agrees eventually as $t\to+\infty$ with $s u(t)+u''(t)$.
* For almost every boundary point the profile $p(t)$ and the weighted reverse
  profile $e^{-d_0 t}p(-t)$ are square integrable on $[0,\infty)$.

This is an internal sufficient condition for `RankOneRadialEquation`.
For a represented eigenrow, `RepresentsEigenrow.constantTerm_automorphic`
uses top-index automorphy and the constant term theorem for the canonical
standard family. The composition of the two unipotent inclusions identifies
its constant term with the one in the profile. Assuming maximal compactness
on the Levis, `HasRankOneHeightEquation.radialEquation` now obtains a finite
exponential-polynomial expansion from `minimalHeightFamily_radial`.
Right invariance under the finite level passes first to the constant term and
then to the normalized sections. Their boundary values equal the profile
pointwise, so both the ray estimates and the required almost-everywhere
identifications follow.

`canonicalTraceClass_of_rankOneHeightEquation` applies the radial criterion
when the simple root set is a singleton, for an adapted frame and under
`InducedFormSmoothStatement` and the compactness hypothesis above. At each
compact open level inside the fixed compact subgroup one line with positive
direction and one $d_0$ must work for all the specified unit residual
eigenrows with $s\ge 1$. The fixed-height automorphy, differential equation
and ray estimates remain hypotheses.
