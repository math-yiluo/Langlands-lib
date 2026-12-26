# Proof of comparison at a regular parameter

`regularNormalization` proves `RegularNormalizationStatement`.
The argument uses the correction theorem of `RootCorrectionProof`
directly on the chamber limits.

## Smooth germs

`IsFamilyGerm.of_analytic` turns a local family of analytic chamber
functions with wall agreement near zero into a smooth family germ.
Since there are finitely many chambers, a single closed ball of positive
radius lies in the region of analyticity and wall agreement. Multiply all
functions by one smooth bump equal to one near the origin and zero outside
the ball. Inside the ball smoothness follows from analyticity, and outside
it each function is locally zero. The common multiplier preserves all
wall equalities.

In `branch_product_germ` each root contributes one of two analytic
functions according to its sign. For adjacent chambers the choices can
differ only at roots parallel to the separating wall's normal. Their
coordinate vanishes on that wall, where the two branch values agree.
This proves the family assertion for the finite product. The relative
shifts, their inverses, and the constant branch one agree at zero, so
the lemma applies to all the required multipliers. Products with a
smooth chamber germ use products of smooth representatives.

## Comparing limits

Put \(F=[f]\), \(G=[g]\), \(U=[\mu]\) in the notation of
`RegularNormalization`. The rank-one relation implies that \(\mu\)
is an analytic unit. `RegularFactors.compare` uses nonvanishing near
zero to obtain

\[
 \bigl(F(t)^{-1} F(t/2)^2\bigr) U(t/2)
  = \frac{F(t/2)}{G(t/2)}F(t)^{-1}.
\]

The expression in parentheses is `halfCorrection`. Applying
`rootCorrection` to the µ-normalized germ leaves its weighted limit
unchanged after multiplication by the product of these corrections.
The displayed identity holds simultaneously for the finitely many root
coordinates in a neighborhood of zero, so the result gives the limit
of `quotientNormalize`.

Multiplying this family by the product of all \(G(t/2)\) yields
`oppositeShift` times the \(r\)-normalized family. This product of
\(G\)-factors is independent of the chamber and tends to one.
`Normalization.shift_limit` pulls it outside the finite weighted sum
and takes the limit.

Finally `Normalization.paired` multiplies the factors in the two
chambers before passage to the limit. Each changed root contributes
\(U(t/2)U(-t/2)\), exactly `pairedCorrection`. Applying `rootCorrection`
to the original product germ proves the paired limit identity.
