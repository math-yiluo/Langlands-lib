# Continuity of the normalized constant term in real orbit coordinates

`realContinuity` proves `RealContinuityStatement`. Write $e(g)=g x_0$ and
$d(m)=m y_0$ for the chosen left orbit homeomorphisms. The operator sends
$f$ to the function
\[
 m\longmapsto \delta_P(d(m))^{1/2}
 \int_{U\times K}\chi(k)(f\circ e^{-1})(k^{-1}j(d(m))u k)\,d\nu(u,k),
 \qquad \nu=\texttt{P.radicalMeasure dg dm}.
\]
This is `LeviChart.constantTerm` in `ConstantTerm.Basic` in the two chosen
coordinates. The proof works for all origins. At $x=e(g)$, the pullback of
$f\circ e^{-1}$ by the left orbit map through $x$ is $a\mapsto f(ag)$,
which is smooth by right translation.

## Compact supports and integration

For a compact input bound $S\subset X$, take the set of conjugates
$k s k^{-1}$ with $k\in K$ and $s\in S$. This is compact by continuity of
twisted conjugation. Its preimage $D$ under the closed embedding
$(y,u)\mapsto j(y)u$ is compact. As in `ParabolicChart.mem_conjPreimage`,
conjugation by $k^{-1}$ undoes conjugation by $k$. Thus a nonzero integrand
requires $(y,u)\in D$. The lemma `compact_coordinates` gives the two bounds
$T=\operatorname{pr}_1D$ and $W=(\operatorname{pr}_2D)\times K$. In
particular `constantTerm_support_bound` confines every output to $T$.

The proof uses only finiteness of $\nu$ on compact sets. This follows from
its definition in `IwasawaChart.radicalMeasure` in both branches, a product
of two Haar measures or the zero measure. The continuous integrand at each
$y$ is supported in $W$, so `integrable_kernel` gives absolute integrability.
This justifies addition under the integral. Scalar multiplication commutes
with the integral as well.

## The square root of the modulus

To compute the modulus as a smooth parameter integral, `smooth_orbit_root`
chooses a nonnegative smooth bump $b$ on $G$ with $b(1)=1$. Fix $y\in Y$
and write $A_y=\texttt{P.adU y}$ for the automorphism of $U$ induced by
$j(y)$. With a fixed Haar measure on $U$ put
\[
 c=\int_U b(A_y u)\,du.
\]
The integrand has compact support because $U$ is closed and $A_y$ is a
homeomorphism. It is positive at the identity, so $c>0$. Left equivariance
of $j$ and `TwistedSpace.ad_left` give
$A_{my}u=i(m)A_y u\,i(m)^{-1}$. Apply
`QuotientIntegration.mulEquivHaarChar_mul_integral_comp` to $A_{my}$ and
$v\mapsto b(i(m)^{-1}v i(m))$. This gives the normalization
\[
 \delta_P(my)c=\int_U b(i(m)^{-1}v i(m))\,dv.
\]
For $m$ in a compact neighborhood with image $L$ under $i$, the integrand
vanishes outside the compact preimage of $L\,\operatorname{tsupp}(b)L^{-1}$
in $U$. The kernel is smooth in $(m,v)$ on $M\times G$.

Here `smooth_integral_at` restricts the measure to the common compact set,
where it is finite. It applies `contMDiff_boundarylessWeightedIntegral` to
the complexified kernel and the continuous inclusion into $G$. The compact
integral agrees with the full one near the chosen point. Taking the real
part and dividing by $c$ gives smoothness of the modulus. Since the Haar
modulus is strictly positive, its square root is smooth too.

## The orbit integral and continuity

For a smooth compactly supported function $F$ on the twisted space, fix
$x=j(y)$. The kernel
\[
 (m,a,b)\longmapsto F((a\,i(m)\,b)x)
\]
is smooth on $M\times G\times G$. Substitute
$(a,b)=(k^{-1},\operatorname{ad}(x)(uk))$. By the commuting actions and
`TwistedSpace.right_eq_left_ad` the result is $F(k^{-1}j(my)uk)$.
This substitution and the weight $\chi(k)$ are continuous. The bound $W$
works for all $m$, so `smooth_integral_at` applies again. Multiplication by
the smooth square root gives `smooth_constantTerm_boundaryless`. This
argument uses smoothness of $i$ and continuity of the twisted adjoint at
the fixed $x$. It does not require the stronger smooth twist hypotheses.

Taking $F=f\circ e^{-1}$ and pulling the result back by $d$ now gives a
complex linear map on manifold tests. Compact support bounds transport by
$e$ and $d^{-1}$, and the transported output bound is closed, so it also
contains the topological supports. For inputs supported on a fixed compact
in one chart, `continuous_chart_eval` gives joint continuity of evaluation.
At each output point, `continuous_constantTerm_eval` integrates this family
on the common compact $W$. The closed graph and partition of unity argument
of [RealTestContinuity](RealTestContinuity.md) then gives continuity in
`testTopology` by `continuous_test_of_chart_eval`.

For every smooth height in the statement, composing with
`continuous_includeCompactTest` gives the asserted continuity in
`almostCompactTopology`. Finally the pointwise formula determines every
value of every output test, proving uniqueness by extensionality.
