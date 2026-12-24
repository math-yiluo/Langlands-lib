# Smooth test compressions on the range of Arthur truncation

`IsCanonicalTruncation` identifies a closed subspace $S$ of the canonical
$L^2(A_G G(F)\backslash G(\mathbb A))$ by the action of its orthogonal
projection. Under pullback to the norm-one quotient, the projected vector
must agree almost everywhere with Arthur truncation of any locally bounded
measurable representative of the pullback. The operator is the norm-one
truncation with the specified torus, cocharacter, reflection data, compact
subgroup, restriction isomorphism and parameter.

`exists_traceClassCompressions_truncation` proves that for any compact
subgroup admitting the specified Iwasawa decomposition and all sufficiently
regular parameters, such a subspace exists and the compression of every
smooth compactly supported adelic test to it is trace class. Regularity here
means a common lower bound, with strict inequality, on all simple root
values of the parameter.

The argument combines the orthogonal projection and rapid decay results for
Arthur truncation with the criterion in `BoundedProjectedTests`.

* `exists_isCanonicalTruncation` uses
  `exists_isOrthogonalL2Extension_of_isIwasawaCompact`. Pullback is an onto
  isometry by the identification of the quotient measures. The inverse image
  of the range of the norm-one projection is closed. Orthogonality identifies
  its projection with the transported operator.
* `exists_boundedProjectedTests_of_truncation` chooses a closed matrix
  embedding of positive size. `canonicalSmoothRational_uniformGrowth`
  supplies the hypothesis of `iwasawaTruncationRapidDecay` for each smoothed
  vector. The exponent-zero Siegel estimate gives boundedness on the whole
  norm-one group by the Siegel covering and rational invariance of the
  truncated function. The latter follows from the local boundedness and
  invariance part of `truncationSelfAdjoint`.
* The continuous smoothing descends to a continuous function on the
  norm-one quotient representing the pullback of the integrated action.
  Its truncation agrees there with restriction of full truncation by
  `normOneTruncation_restrict`. Transport of the bound gives essential
  boundedness on the canonical quotient. The criterion now applies with
  one regularity threshold for every test and vector.

The conclusion concerns compressions to the truncation range. Identifying
spectral subspaces controlled by this range requires additional estimates.
