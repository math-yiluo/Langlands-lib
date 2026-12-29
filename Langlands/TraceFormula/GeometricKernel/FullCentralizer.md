# The full adelic twisted centralizer and its orbit

Write \(A=G(\mathbb A_F)\), \(H=G(\mathbb A_F)^1\) and \(Z\) for the
canonical positive split centre. Let \(\theta\) be an automorphism of the
connected reductive group \(G\) and \(d\) a rational point in the adeles.
Write \(B\) and \(C\) for its twisted centralizers in \(A\) and \(H\),
respectively. The convention for the centralizer equation is
\(x^{-1}d\theta(x)=d\).

`adelicCentreProduct` identifies \(Z\times H\) with \(A\) by multiplication.
This reparametrizes `intrinsicNormOneDecomposition` by `positiveCentreEquiv`.
Both preserve their chosen measures, so the product of
`positiveCentreHaarMeasure` with the norm-one Haar measure maps to the
ambient Haar measure with no scalar correction.

`fixedPositiveCentre` is the closed subgroup \(U=Z^\theta\).
Since the twist preserves \(Z\), injectivity of `positiveCentreLogEquiv`
and naturality of `characterLog` identify membership in \(U\) with
fixedness of the logarithm under the real character dual map.

In product coordinates the twist acts separately on the two factors
and \(d\) has coordinates \((1,d)\) by the product formula. Thus the
centralizer equation for \((z,x)\) is equivalent to \(\theta(z)=z\) and
\(x\in C\). Restricting the topological group isomorphism gives
`fullCentralizerProduct`, from \(U\times C\) onto \(B\). Passing to left
cosets by `leftQuotientProdHomeomorph` gives `fullOrbitProduct`,
\[
 (U\backslash Z)\times(C\backslash H)\ \simeq\ B\backslash A,
 \qquad ([z],[x])\longmapsto[zx].
\]
These identifications hold without a regularity assumption on \(d\).
