# Comparing the projected stable subgroup with the target stable subgroup

`specialProjectionComparison` proves `SpecialProjectionComparisonStatement`
from `SpecialProjectionComparison`. The main construction is
`Enlargement.InnerProjection.nonempty_comparison`.

Write \(H_P,H_Q\) for the ambient groups, \(I_P,I_Q\) for their enlarged
stable subgroups, and \(j_P,j_Q\) and \(z_P,z_Q\) for the maps of the chart
group and the auxiliary tori. Write \(p:H_P\to H_Q\) for the ambient map
of an inner projection \(f\). The starting point is `HomImage.exists_image`
applied to the composite \(I_P\to H_P\to H_Q\). It gives a smooth connected
image \(j:J\hookrightarrow H_Q\) and an fppf map \(\pi:I_P\to J\).

## Geometric points of the image

`stable_points` lifts an ambient geometric point along the surjective
multiplication map. For a decomposition \(z_P(t)j_P(g)\), membership in
\(I_P\) is equivalent to \(g\in I(q)\), the original stable subgroup on
geometric points. Indeed, \(I_P\) contains the auxiliary torus, and its
preimage along \(j_P\) is the original stable model.

Since \(p\) preserves the original group, `image_points` obtains

\[
j(J(\overline F))=\{z_Q(t)j_Q(g)\mid t\in Z_Q(\overline F),\ g\in I(q)\}.
\]

One inclusion uses surjectivity of \(\pi\) on geometric points. The other
lifts \(t\) along the auxiliary torus projection. Both lifts use local finite
type and scheme surjectivity over an algebraically closed field.

## Conjugation and the inner discrepancy

For an identification by \(y\), ordinary conjugation by \(y^{-1}\) takes
\(I(q)\) to \(I(r)\). The central factor \(z_Q(t)\) is unchanged under
conjugation by \(j_Q(y^{-1})\). Applying the two point descriptions, first
with the given identification and then with its inverse, proves equality of
the conjugated image and \(I_Q\) on geometric points. `image_conjugate`
uses `SubgroupFunctor.range_le_of_algClosed_points` in both directions.
The subgroups are closed and the sources are smooth, hence reduced over the
algebraic closure. Their equal subgroup functors give the desired geometric
isomorphism \(e:J_{\overline F}\simeq (I_Q)_{\overline F}\). Connected
reductivity transfers along \(e\) and descends to \(J\).

`TwistedInnerForm.Identifies.inner` gives a discrepancy \(c_\sigma\in I(r)\)
for conjugation on the original stable subgroup. Its image under \(j_Q\)
lifts to a point of \(I_Q\). In `image_inner`, evaluation of the defining
square of \(e\) on a product \(z_Q(t)j_Q(g)\) shows that this lift acts by
conjugation on the entire image as required. The central factor transforms
only by the Galois action.

## The common kernel

`jointKernel` presents the kernels of the inner and ambient maps by a single
rational torus \(K\). Its inclusion into \(H_P\) factors through \(I_P\).
`restrict_kernel` obtains the resulting closed central embedding
\(l:K\to I_P\) and identifies its range with the kernel of \(\pi\) on
all test schemes. Indeed, \(j\) is monic, so killing a point by \(\pi\)
is equivalent to killing its image in \(H_P\) by \(p\). Monicity of the
inclusion of \(I_P\) then identifies that point with a point in the range
of \(l\). The compatibility with the inner kernel follows by substituting
the factorization into the given geometric identity.
