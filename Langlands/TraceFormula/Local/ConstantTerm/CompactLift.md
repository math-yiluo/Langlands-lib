# Lifting a finite measure through a compact surjection

Let \(p:X\to Y\) be a continuous surjection of compact Hausdorff spaces
and \(\nu\) a finite Borel measure on \(Y\). The lemma `compact_measure_lift`
produces a finite Borel measure \(\mu\) on \(X\) satisfying
\[
 \int_Y f(y)\,d\nu(y) = \int_X f(p(x))\,d\mu(x)
 \qquad (f\in C(Y,\mathbb C)).
\]
The conclusion concerns integrals of continuous functions. It requires
no regularity hypothesis on \(\nu\).
This form suffices for integration over the compact set of lifts in
[AuxiliarySmoothProof](AuxiliarySmoothProof.md).

Pullback embeds the real continuous functions on `Y` in those on `X`,
written as compactly supported functions since both spaces are compact.
Integration on `Y` gives a linear functional on the range. Surjectivity
ensures positivity because a function with nonnegative pullback is itself
nonnegative. The range contains the constants. For any real continuous
function on `X`, adding the constant given by its uniform norm makes
it nonnegative.

These are the hypotheses of Mathlib's `riesz_extension` for the positive
cone. Represent the resulting positive linear functional by
`RealRMK.rieszMeasure`. This measure is finite by compactness, and
`RealRMK.integral_rieszMeasure` gives the integral identity for real
functions. Apply the identity to the real and imaginary parts to obtain
the complex statement.
