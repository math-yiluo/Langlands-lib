# Transports induced by alignments are bijective on classes

This module proves `TorusResolution.InducedBijectiveStatement`, stated in
`InducedTransport`, as the theorem `TorusResolution.inducedBijective`: if a
transport \(\varphi\) of the complexes of adelic class groups of two torus
resolutions is induced by an alignment \(A\) and a correction \(B\)
(`Alignment.Induces`), then \(\varphi\) is bijective on degree-zero classes.
Only the first three clauses of `Alignment.Induces` are used: the components
\(\varphi_a\), \(\varphi_b\), \(\varphi_c\) send the class of an adelic point
\(x\) to the class of \(h(x)\), where \(h\) is the isomorphism
\(A.a\), \(A.b\) or \(A.c\) of tori over the algebraic closure, evaluated on
geometric adelic points. The correction terms play no role.

## Evaluation on geometric adelic points

For a morphism \(h\) of group schemes over \(\bar F\), `atWide h` is its
evaluation on points with values in \(\bar F\otimes_F\mathbb A_F\), through
`Lie.affineBaseChangeEquiv`, which identifies such points of the base change
with points of the original group.

- `atWide_comp` and `atWide_id`: evaluation is functorial,
  `atWide (h ≫ h') x = atWide h' (atWide h x)` and
  `atWide (𝟙 _) x = x`.
  Both follow by unfolding, since the points of the base change are acted
  on by postcomposition.
- `atWide_diagonal`: evaluation commutes with the diagonal embedding
  `Adelic.diagonal` of geometric points \(G(\bar F)\) into geometric
  adelic points. The diagonal is induced by the \(\bar F\)-algebra map
  \(\bar F\to\bar F\otimes_F\mathbb A_F\), \(a\mapsto a\otimes1\), and
  `Lie.affineBaseChangeEquiv_naturality` says that the identification of
  points commutes with \(\bar F\)-algebra maps of coefficients. The image
  of a diagonal point is the diagonal image of the evaluation of \(h\) on
  \(\bar F\)-points. `atWide_diagonal_mem` records that the image lies in
  the range of the diagonal.

## Bijectivity on class groups

`classes_bijective`: let \(e\) be an isomorphism of tori \(T\) and \(T'\)
over \(\bar F\), and let \(f\) be a homomorphism of the adelic class groups
\(T(\bar F\otimes\mathbb A_F)/T(\bar F)\to T'(\bar F\otimes\mathbb A_F)/T'(\bar F)\)
with \(f(\bar x)=\overline{e(x)}\). Then \(f\) is bijective.

- Surjective: the class of \(y\) is the image of the class of
  \(e^{-1}(y)\), by functoriality.
- Injective: if \(e(x)\) is a diagonal point \(d\), then
  \(x=e^{-1}(e(x))=e^{-1}(d)\) is diagonal by `atWide_diagonal_mem`.

## The theorem

`ThreeTori.onH0_bijective_of_lifts` combines three instances of
`classes_bijective` with `CoeffComplex.Transport.onH0_bijective` (module
`TransportBijective`), which says that a transport with bijective
components is bijective on degree-zero classes. `inducedBijective` applies
it to the isomorphisms \(A.a\), \(A.b\), \(A.c\) of the alignment, whose
clauses in `Alignment.Induces` are exactly the hypotheses.
