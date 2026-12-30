# The image in degree one for anisotropic covering tori

This is a cochain version of the comparison in the first step of J.-P. Labesse,
*Stable twisted trace formula: elliptic terms* (2004), proof of Lemma IV.1.3,
p. 511. The normalization removes the first cochain from the image
calculation for one resolution.

For a resolution `R`, write \(C(U)\) for `Adelic.Classes U` and \(\Gamma\)
for the absolute Galois group. The map defining the index in `EllipticIndex`
is induced by
\[
 [C(S_{\rm sc})\xrightarrow{rf}C(T)\xrightarrow{v}C(V)]
 \longrightarrow [C(T_{\rm sc})\xrightarrow{r}C(T)\longrightarrow 1],
 \qquad (f,\mathrm{id},1).
\]
Both complexes are placed in degrees \(-2,-1,0\). In formulas for cochains
we denote the maps on adelic classes by the same letters as the maps of tori.

`CoeffComplex.normalized` is the subgroup of total degree-zero cycles
whose two-cochain is identically one. The `toralImage` of `R` consists of
the ambient classes of images of these cycles. They have representatives
\((1,b,1)\) where \(b\) is a locally constant one-cocycle in \(C(T)\)
and some \(c\in C(V)\) satisfies \(v(b_\sigma)=\sigma(c)/c\).

`range_eq_toralImage` proves that this is the entire image if \(S_{\rm sc}\)
is anisotropic. Given a cycle \((a,b,c)\), `Adelic.vanishesTwo_classes`
from `LevelTensor` supplies a locally constant one-cochain \(u\) with
\(\partial u=a\). Divide the cycle by the boundary of \((u,1)\).
`adelicCoefficient` gives the discrete actions needed for `toCycles`.
The resulting cycle has the same class and first coordinate one.
