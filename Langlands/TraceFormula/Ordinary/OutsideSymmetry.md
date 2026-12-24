# Reversal of the imaginary spectral parameter

This module derives a symmetry of the outside coefficients of Arthur,
*A stable trace formula I*, §3, (3.7)–(3.10). It handles simultaneous
conjugation of the local Euler factors, as needed when a Weyl element
negates the spectral parameter. The local hypothesis `Satake.ConjugateFactors`
compares factors with a common weight and at each place outside \(V\).
The symmetry concerns the full coefficient on the Levi quotient.

For a partial product with ratio \(r\), `axisRatio` is
\(b(t)=\overline{r(t)}/r(t)\). Finite order gives meromorphicity, and
the ratio has modulus one on the dense regular domain. The analytic
phase of `OutsideUnitary` consequently has modulus one everywhere.
`PartialL.reverse` conjugates the product and preserves its twist scale,
so the new ratio is \(\overline{r(-t)}\) and its corresponding quotient
is \(b(-t)^{-1}\).

The same reciprocal identity holds for the analytic phases. The proof
takes punctured limits using negation on the parameter and nonvanishing
of the original phase. Differentiating the reciprocal and the negation
introduces two minus signs, so the logarithmic derivative is the original
one evaluated at \(-t\). Applying this to every factor of the polynomial
in `OutsideRankOne` proves `partialCoefficient_reverse`.

`Satake.Products.reverse` conjugates each convergent Euler product in a
right half-plane. The resulting continuations have finite order by
reflection. Uniqueness of the continued coefficient then proves
`Satake.r_reverse` for any finite-order choices at the two labels.
