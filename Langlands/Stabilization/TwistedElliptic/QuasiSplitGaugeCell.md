# An open cell criterion for absolute quasi-split volume

`QuasiSplitGaugeCellStatement` asks for a single positive compact continuity
test whose translates can be counted arithmetically and whose gauge mass is
computed with the same coefficients. The file proves that this statement,
`AdelicHorosphereMeanStatement` and `WeightedIdealCountStatement` together
imply `QuasiSplitGaugeVolumeStatement`.

## The test

Let \(G\) be simply connected and quasi-split over the number field \(F\).
Take any `GaugeLevel` satisfying `ProductNormalized`, and write \(m\) for
the adelic measure `a.m.map Subtype.val`. Thus the prescribed product of
local factors for the level rectangle is its \(m\)-mass times the \(d\)-th
power of `unitBallCovolume F`. No absolute value of the rational covolume
is prescribed by this product condition.

The test uses a cocharacter with geometric Borel dynamic parabolic and
unipotent subgroup \(U\). Choose a relatively compact rational fundamental
domain for \(U\) with Haar mass one, a compactly supported probability on
\(G(\mathbb A_F)\), and a compact set \(K\) of positive \(m\)-mass with
\(m\)-null boundary. These choices are existential. Write \(z_n\) for
`horosphereCount` with these choices, using right translation by the inverse
\(n\)-th power of the archimedean ray at one, and \(M=m(K)\).

`HasIdealExpansion z M` asks for finitely many number fields \(E_i\), radii
\(0<r_i<1\), positive integer weights \(w_i\), and a family of real
coefficients \(c_b\) and tuples of nonzero fractional ideals \(I_{bi}\).
Write \(d_i=[E_i:\mathbb Q]\), \(V_i=\) `unitBallCovolume` of \(E_i\),
and \(x_{ni}=\exp(w_i)^n\). With the mixed-space ball \(B_i\) of radius
\(r_i\) about one, the two required identities are

\[
 z_n=\sum_b c_b\prod_i\frac{\#(I_{bi}\cap x_{ni}B_i)}{x_{ni}^{d_i}},
 \qquad
 M=\left(\prod_i\frac{r_i^{d_i}}{V_i}\right)
    \sum_b c_b\prod_i N(I_{bi})^{-1}.
\]

The family in the second sum must be summable. The first identity must hold
for every natural \(n\). The statement imposes these numerical identities
without specifying how the fields or coefficients arise.

## Origin of the criterion

The intended source of these identities is unfolding in the open cell
\(U^- T U\). Here is the motivation for the powers in the count. In
fundamental weight coordinates one expects the torus parameters to be
nonzero elements of number fields, with the Borel modulus equal to the
square of the product of the absolute norms of the coordinates. Moving the
inverse ray past the right unipotent variable in the unfolded integral
contributes the inverse modulus. If one incorporates the square root of the
modulus at the translated torus parameter into the orbital integral, the
product formula on rational torus points leaves the factor
\(\prod_i x_{ni}^{-d_i}\). The same square root is the factor that remains
from the cell Jacobian after converting multiplicative torus measures into
additive coordinate measures. An expansion of the finite weights into ideal
indicators would then give reciprocal ideal norms on integrating. These
considerations motivate the criterion. The construction of such a test and
the matching of its gauge mass with the second formula are outside the
proof in this file.

## Proof of the reduction

`idealCount_density` computes the volume of the unit ball in mixed space by
writing it as a product of intervals and discs. The factors are \(2\) and
\(\pi\) in ordinary Lebesgue measure. Scaling by \(r\) multiplies volume
by \(r^{[E:\mathbb Q]}\). Dividing by the integral lattice covolume gives

\[
 \frac{r^{[E:\mathbb Q]} 2^{r_1}\pi^{r_2}}
      {2^{-r_2}\sqrt{|\operatorname{disc} E|}}
 = \frac{r^{[E:\mathbb Q]}}{\operatorname{unitBallCovolume}(E)}.
\]

This accounts for the factor \(2\pi\) per complex place in the unit-ball
convention. Since each \(x_{ni}\) tends to infinity, the weighted count
statement with this density gives \(z_n\to M\) in `HasIdealExpansion.tendsto`.

In `quasiSplitGaugeVolume_of_cell` we use the Haar measure and fundamental
domain \(D\) supplied by the strip condition. By `GaugeLevel.domain_mass`,
semisimplicity gives \(m(D)=a.t>0\). The horosphere mean statement gives
Cesàro limit \(M/a.t\), and the arithmetic limit gives Cesàro limit \(M\).
Uniqueness of limits and positivity of \(M\) give \(a.t=1\).
