# Smooth adelic descent with a character density

For a smooth affine group \(M\) over a number field \(F\), a rational
character \(\chi\) of \(M\) and \(c\in\mathbb R\), `heightDensity` is the
complex-valued function
\[
 \delta(m)=\exp(c\,H_M(m)(\chi))=|\chi(m)|_{\mathbb A}^{c}.
\]
This expresses a density in the coordinates of `AdelicCharacterLog`.
For instance, a modulus given by the adelic absolute value of a rational
character has square root given by \(c=1/2\). The identification of a
particular parabolic modulus with such a character is separate.

`smooth_heightDensity` proves adelic smoothness. On each infinite slice
the logarithm is a smooth archimedean character logarithm plus a constant.
The compact open subgroup of the finite points maps to a compact subgroup
of the adelic points, on which the logarithm vanishes.

`smooth_descend` applies to any adelically smooth density and a compactly
supported adelically smooth test \(f\) on the ambient smooth affine group.
The inclusion in the Iwasawa chart must be the adelic map of an algebraic
homomorphism \(j:M\to G\). In the integral defining `OutsideKernel`'s descent,
\[
 \delta(m)\int_{U\times K} f(k^{-1}j(m)uk)\,d(u,k),
\]
`support_box` supplies one compact set containing all contributing pairs
\((m,u)\). Its projection onto \(U\), times \(K\), gives a compact
parameter space independent of \(m\). Pulling back the product measure to
this subtype gives a finite measure. Apply `OutsideSmoothAverage` with
translations \(k^{-1}\) and \(uk\), then multiply by the density. For the
product one intersects right levels and uses smooth complex multiplication
on infinite slices.

`smooth_descend_ordinary` specializes this argument to `adelicTest` of an
ordinary Hecke test and `heightDensity`. It supplies the smoothness
hypothesis on the descended function used in `OutsideSplitInduction`.
