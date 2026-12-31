# Counting with lower constant terms

Fix a maximal split torus, a positive system, an adapted frame, and an open
compact level contained in the chosen compact subgroup. Index standard faces
by subsets of the simple roots. `lowerCutoffFaces` selects the faces of
codimension at least two. For one such face $S$, `cuspidalFaceImages` is the
family of ordinary constant terms at $S$ of smooth representatives of discrete
eigenrows, subject to vanishing on every strict subface of $S$. The condition
is on the actual functions and includes all real eigenvalues. It entails no
choice of a decomposition of a boundary representation.

`HasMaximalSectorCount.traceClass_of_lower_images` proves the discrete trace
class estimate assuming the maximal sector estimate for the frame and
`HasPolynomialRowSpan` for each of these families at every such level. Thus the
span of each finite sample with eigenvalues of absolute value at most $R$ must
have dimension at most $C R^k$ for $R\geq 1$. The constants may depend on the
level and face. The theorem does not establish these analytic hypotheses.

The proof combines the following internal arguments.

* `representedFaceRows` projects `representedFacePairs` onto the Hilbert
  coordinate. When all lower faces are constrained, the resulting subspaces
  are orthogonal across distinct eigenvalues. Apply
  `orthonormal_of_orthogonal_submodules` inside them, preserving smooth
  representatives. `HasMaximalSectorCount.lower_kernel` applies the maximal
  sector estimate to their sum and `EigenrowBoundOn.span` to finite samples.
* `HasMaximalSectorCount.of_lower_images` uses `HasPolynomialRowSpan.of_flag`
  to discard constraints by decreasing cardinality. At a face $S$ every strict
  subface is smaller and still constrained. Project the represented pairs to
  the Hilbert vector and the constant term at $S$. The zero fibre restores the
  constraint, and the image satisfies the equation for the common endomorphism
  from `exists_standardFaceOperator`. This gives the hypotheses of
  `HasPolynomialRowSpan.of_image` without a linear choice of representatives.
* With no constraints left, take an orthonormal joint finite basis for the
  residual summands at a sufficiently small level. Its finite samples have
  cardinality equal to their span dimension. `eigenrowBoundOn_of_spanning`
  passes the estimate to the residual sector, then level inclusion and
  `residualCount_iff_canonicalTraceClass` give the conclusion.
