# Matching nonidentity diagonals with one variable local factor

`GoodPlaceKernelReductionStatement` is an internal sufficient condition for
[the good-place trace comparison](TamagawaSphericalComparison.md). It separates
matching of scalar geometric terms from construction of the local action on
the two Hilbert spaces. The input is `GoodPlaceKernelMatchingStatement`.

## The geometric input

Keep the number field Hasse principle and all the hypotheses on the group,
levels, lower dimensions, quasi-split inner form and two fundamental domains
of `GoodPlaceTraceComparisonStatement`. Off a finite set of finite places,
ask for a topological group isomorphism \(i:A(F_v)\to A_0(F_v)\) and one
factor \(w\) on each adelic group. Write \(L=A(F_v)\). The projection \(p\)
to \(L\) is evaluation at \(v\) on the first side and evaluation followed
by \(i^{-1}\) on the second. The insertion \(j\) puts the local point,
transported by \(i\) on the second side, at \(v\) and the identity elsewhere.

`GaugeLevel.IsAwayFactor` requires a continuous \(w\) with \(w(1)=1\),
invariant on both sides by \(j(L)\). For every locally constant compactly
supported \(b\) on \(L\), the function
\[
  g_b(x)=w(x)b(p(x))
\]
must have compact support. For \(b=1_K\), with \(K\) any compact open
subgroup, every bounded operator representing the rational kernel of
\(g_b\) on the specified domain must be trace class. This condition is
conditional on the kernel realization. Construction of that operator is
part of the reduction. The arithmetic input requires no family of Hecke
operators, no multiplication identities and no choice of local Haar measure.

With \(m\) the given product-normalized measure on the full adelic group
and \(D\) its given rational fundamental domain, `GaugeLevel.awayRemainder`
is the real number
\[
 \int_D \left(\sum_{q\in A(F)}\Re g_b(x^{-1}qx)-\Re g_b(1)\right)\,dm(x).
\]
Here the sum indexes the rational image subgroup. The two remainders must
agree for every such \(b\) with the **same** choices of \(i,w,w_0\).
The expression uses the Lean integral. Integrability for corner tests is
intended to follow from trace class and continuity of the kernel.

## Reason for the reduction

In the normalization \(\nu(K)=1\), the corner unit is \(1_K\). Convolving
\(g_{1_K}\) along the inserted local group with a bi-invariant \(b\), on
either side, should give \(g_b\). Thus bounded local convolution and trace
class at the unit should give trace class throughout the corner. The
identity contribution then uses the mass of the domain for \(m\), since
\(g_b(1)=b(1)\). No rescaling to probability measure is intended.

The motivation for fixing the away factors comes from R. Kottwitz,
*Tamagawa numbers*, §§4–5, pp. 640–645, especially pp. 642–643
(`kottwitz-1988-tamagawa-numbers`, SHA-256
`c2d49683af6aa19ac0796a54dfacec4801f17af0ce83d098bf9505ac32c9389c`).
There the stable orbital terms cancel before specialization to the
hyperspecial algebra. The input here requires the scalar equality for all
local test functions and trace class for actual rational kernels. It retains
the Hasse principle hypothesis for all types. These are internal conditions.
This module states the input and the reduction and proves neither.
