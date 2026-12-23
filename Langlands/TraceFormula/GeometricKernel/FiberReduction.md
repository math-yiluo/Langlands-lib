# Integrating the orbit cutoff

Use the coordinates \(y,r=(v,m,k)\) and measures \(dy,dr\) of
`SplitDisintegration`. Write \(D_t(y,r)\) for `fiberDiagonal`. Assume
\(D_t(y,r)=D_t(0,r)\) for all \(y,r\). The definition `reducedDiagonal`
then gives the expected result of integration in \(y\),
\[
  D_t(0,r)\,\operatorname{conjugationWeight}_J(z,k).
\]

`integral_fiberIntegrand_left` proves this pointwise in \(r\) by pulling
the constant factor through the integral and applying `integral_splitGamma`.
When `fiberIntegrand` is integrable on the product, `integral_fiberIntegrand`
applies Fubini in this order, proving integrability of `reducedDiagonal`
and equality of the integrals.

There is a sufficient condition uniform in the translation. Suppose
\(D_t(0,\cdot)\) is integrable. For \(z\) in a given compact set, take
the majorant \(g\) from `orbitGamma_majorant`. Then
`fiberIntegrand_majorant` bounds the norm of the product integrand by
\[
  g(y-L_Jt)\,\lVert D_t(0,r)\rVert.
\]
Translation invariance and product integration make this an integrable
bound. The diagonal pulled back along the second projection is almost
everywhere strongly measurable, and the other factor is measurable by
`measurable_orbitGamma`. This proves `integrable_fiberIntegrand`.

`relativeIntegral_reduced` combines the sufficient condition with
`relativeIntegral_fiber` under its hypotheses on the action, character,
test and set. It proves integrability on the parabolic quotient and
expresses the relative integral as the same fixed positive multiple of
the integral of `reducedDiagonal`. Invariance of the weighted diagonal
and integrability at zero are hypotheses of this reduction.
