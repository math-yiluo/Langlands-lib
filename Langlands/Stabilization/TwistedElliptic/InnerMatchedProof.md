# Constructing matched closed embeddings

`innerMatched` proves `InnerMatchedStatement`. Let \(B\) denote the
inner group of the enlargement, \(H\) its original ambient group and
\(e:B_{\overline F}\simeq H_{\overline F}\) the given inner isomorphism.
The key is to enlarge a faithful representation of \(H\) before descending
its pullback to \(B\).

## Repetition and closedness

The connected reductive group \(H\) is smooth and affine over \(F\).
`IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid` over this field
gives a closed embedding \(\tau:H\to\mathrm{GL}_n\). For any positive
\(m\), tensor it with the trivial representation of dimension \(m\), then
reindex the product basis by \(\mathrm{Fin}(nm)\). Write \(\tau'\) for this
representation.

`copies_closed` tests monicity on arbitrary schemes over the base. Equality
of two repeated point matrices gives equality of their original matrices
by taking the entries with second index zero in both the row and the
column, undoing the reindexing. The original closed embedding is monic, so
the two points are equal. `HomImage.isClosedSubgroup_of_mono` now applies
to the smooth connected affine source and the affine finite-type target.

## Obtaining equivariance

Write \(c_\sigma\) for the image of the twisting cochain under \(P.j\).
Put \(r(x)=\tau(e(x))\). The inner descent formula and the rationality of
\(\tau\) give
\[
 \sigma(r(x))=\tau(c_\sigma)^{-1} r(\sigma x)\tau(c_\sigma).
\]
The cochain is locally constant, hence the corrections are constant on
some neighbourhood of the identity. `conjugate_copies` applies
`InnerMatrixDescent.exists_equivariant_copies` to obtain a positive \(m\)
and a matrix \(T\) for which \(T(r(x)\otimes I_m)T^{-1}\) is equivariant.
`reindex_conjugation` carries this equation to the reindexed basis. Denote
the resulting conjugating matrix by \(T'\).

## Descent to the number field

Form the geometric group homomorphism by composing \(e\), the base change
of \(\tau'\) and the inner automorphism of the base-changed general linear
group defined by the point \(T'\). `point_formula` computes its action on
coefficient points. The comparison for extension of morphisms respects
composition, the rational representation acts by its original point
matrices, and `InnerFormTransport.geomIso_innerIso` computes the last map
as conjugation. The result is \(T'\tau'(e(x)){T'}^{-1}\).

The Galois action on general linear group points acts entrywise, as seen
by applying naturality to the standard representation. Thus the preceding
equivariance is exactly the hypothesis of
`DiagramQuotientDescentProof.exists_hom_of_equivariant` for our smooth
affine source and affine target. The algebraic closure is a separable
closure in characteristic zero. This gives a homomorphism \(\rho\) over
\(F\) whose base change is the displayed composite. Both outer arrows
of that composite are isomorphisms and its middle arrow is a closed
immersion. `IsClosedSubgroup.of_baseChange_of_isAffine` reflects this
closedness back to \(F\). Finally \(A={T'}^{-1}\) conjugates
\(\rho(x)\) to \(\tau'(e(x))\) for every geometric \(x\), as required.
