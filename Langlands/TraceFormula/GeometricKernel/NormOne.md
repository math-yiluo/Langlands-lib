# Comparing norm-one restriction with central averaging

Arthur's ordinary geometric kernel in *The trace formula in invariant
form* (1981), §2, pp. 12–13, uses a test on \(G(\mathbb A)^1\).
The function `GeometricKernel.Adelic.average` in the adelic kernel integrates
an ambient function over the full positive split centre \(A_G\). Its
normalization is `RestrictionSplitCentre.positiveCentreHaarMeasure`, the
measure compatible with ambient Haar and the unscaled norm-one Haar.
This module derives the conversion between these two operations from the
product decomposition in `Langlands.Global.AdelicPrincipalQuotientProduct`.

Write \(g=z n\) in the coordinates \(A_G\times G(\mathbb A)^1\) of
`centreCoordinates`. For functions \(w\) on \(A_G\) and \(f\) on the
ambient group, the two constructions are
\[
  \operatorname{normOnePullback}(f)(zn)=f(n),\qquad
  \operatorname{fibreLift}(w,f)(zn)=w(z)f(n).
\]
The pullback agrees with \(f\) on the norm-one subgroup and depends only
on its restriction there. `fibreLift_continuous` and
`fibreLift_hasCompactSupport` hold when both inputs have the corresponding
property. For the support argument take the product of the support closure
of \(w\) and the intersection of the support closure of \(f\) with the
closed norm-one subgroup, and apply the inverse coordinate map.

`exists_fibreWeight` constructs a continuous compactly supported density
of mass one. The centre is closed as the inverse image of the identity
under projection to the second factor. A nonnegative compactly supported
continuous function nonzero at the identity therefore exists and has
positive Haar integral. Divide by that integral.

Centrality and left invariance of Haar give `average_mul_centre`. Hence the
average is itself the pullback of its restriction to \(G(\mathbb A)^1\).
For every density of integral one, `average_fibreLift` gives the identity
\[
  \operatorname{average}(\operatorname{fibreLift}(w,f))
   = \operatorname{normOnePullback}(f).
\]
On norm-one points this follows by taking the constant factor \(f(n)\)
out of the integral. This identity uses the specified lift. An arbitrary
extension with prescribed restriction may have a different average.
Smoothness and level conditions on the lift are separate issues.
