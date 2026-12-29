# Normalized constant terms on tests tensored with Haar lines

`testMeasures` proves both parts of [TestMeasuresStatement](TestMeasures.md).
For each fixed chart and character, and each choice of origins in the real
case, one complex-linear map on the algebraic tensor products realizes the
integral in every pair of Haar coordinates. Continuity concerns the maps in
these coordinates.

## Two change laws

Write $V,W$ for the test spaces and $c_\mu$ for `testCoord μ V`, with the
same convention for $W$. Fix reference Haar measures $\mu$ on $G$ and $\nu$
on $M$. For other Haar measures $dg,dm$, Haar uniqueness gives
$dg=a\mu$ and $dm=b\nu$ with $a,b>0$. Their images in $\mathbb C$ are
`ratio dg μ` and `ratio dm ν`.

By `HaarLine.testCoord_change`, $c_{dg}=a^{-1}c_\mu$. In particular
$c_{dg}(a\,c_\mu^{-1}f)=a\,a^{-1}f=f$, so injectivity gives
$c_{dg}^{-1}f=a\,c_\mu^{-1}f$. On the output $c_{dm}=b^{-1}c_\nu$.
Thus `inHaarCoordinates_change` gives, for every tensor map $T$,

$$
 c_{dm}\,T\,c_{dg}^{-1}=(a/b)\,c_\nu\,T\,c_\mu^{-1}.
$$

`constantTerm_measure_change` applies `constantTermMes` to the positive
Haar scalar factors $a,b$. For every function $F$ on the ambient twisted
space, the normalized constant term of [Basic](Basic.md) satisfies

$$
 P.\mathrm{constantTerm}_{dg,dm,\chi}(F)
   = (a/b)\,P.\mathrm{constantTerm}_{\mu,\nu,\chi}(F).
$$

## Construction and uniqueness

In `inHaarCoordinates_bijective`, `LinearEquiv.arrowCongr` applied to
$c_\mu$ and $c_\nu$ identifies the space of tensor maps with the space of
operators from $V$ to $W$. Given continuous operators $D_{dg,dm}$ with the
prescribed pointwise formula, `lift_constantTerm` takes the preimage of
$D_{\mu,\nu}$ under this bijection. For arbitrary $dg,dm$, the two change
laws imply that the coordinates of this preimage and $D_{dg,dm}$ agree at
every output point. Evaluations separate tests, so the operators agree and
the coordinate map is continuous. Any other solution agrees in the reference
coordinates by the same pointwise formula. Injectivity gives uniqueness.

## The two test spaces

* For `schwartzMes`, composing the continuous character with
  `Units.continuous_val` gives continuity of its complex values. Together
  with local constancy of the modulus, this lets `constantTermSchwartz`
  supply the linear operators. For every output seminorm $p$ and linear operator
  $D$, the pullback $p\circ D$ is one of the seminorms defining the input
  `schwartzTopology`. This proves continuity in `continuous_schwartz_linear`.
* For `manifoldMes`, write $e(g)=g x_0$ and $d(m)=m y_0$ for the left orbit
  charts. For smooth twists and a smooth inclusion $P.i$, `realContinuity` supplies
  an operator continuous for `testTopology` whose value on $f$ at $m$ is
  the constant term of $f\circ e^{-1}$ at $d(m)$. These are the input and
  evaluation points used in the common construction.
