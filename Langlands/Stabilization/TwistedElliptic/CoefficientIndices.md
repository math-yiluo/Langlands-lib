# Two index calculations for the twisted elliptic coefficient

`Langlands.Stabilization.TwistedElliptic.CoefficientIndices` isolates the
algebraic counting argument in the comparison of twisted elliptic
coefficients. Its model is the calculation following (6.4.13) through the
simplification of (6.4.14) in Kottwitz and Shelstad, *Foundations of
twisted endoscopy*, Astérisque 255 (1999), pp. 99–101.

## Inputs

For additive abelian groups take maps \(X\xrightarrow{b} Z\xrightarrow{r}Y\)
with \(rb\) injective. In the application \(X\) and \(Z\) are respectively
the invariants and coinvariants of the rational characters of the ambient
group under the twist. Then \(b\) is the natural projection and \(r\) is
restriction to an adapted elliptic centralizer. The calculation allows
\(Y\) to have torsion.

The other data are an exact sequence
\[
 0\longrightarrow\operatorname{coker}r\xrightarrow{\partial} C
 \xrightarrow{p} T
\]
and bijections \(\operatorname{im}p\simeq D\) and \(\ker r\simeq P\).
In the intended comparison \(C\) is the component group of the Galois
fixed points of the central quotient, \(P\) is the component group of the
overlap with the connected fixed centre, and \(D\) gives the degree-one
cokernel order. An identification with a dual group suffices once one
supplies a bijection of the underlying finite sets. Surjectivity onto
\(T\) plays no role.

## Calculation

Write \(i(f)\) for the index of the image of \(f\). Injectivity gives
\(bX\cap\ker r=0\), hence \([bX+\ker r:bX]=|\ker r|\). The image of
\(bX\) under \(r\) has index \([Z:bX+\ker r]\) in \(rZ\).
Multiplying indices gives `restriction_indices`,
\[
 i(b)i(r)=i(rb)|\ker r|.
\]
Counting kernel and image of \(p\) gives
`CoefficientIndices.component_count`, namely \(|C|=i(r)|D|\).
Substitution in `CoefficientIndices.order_eq` gives
\[
 i(b)|C|=|D|i(rb)|P|.
\]
These products also hold with Lean's convention of zero cardinality for
infinite types. The argument uses no division.

`coefficient_indices` casts the result to the reals. When
\(J=i(b)\), \(c=i(rb)\) and \(d=|D|\), it gives \(J|C|=dc|P|\).
Realizing the exact sequence, the bijections and these three comparisons
for particular data requires additional input. In particular this count
does not establish Haar normalization or Galois duality.
