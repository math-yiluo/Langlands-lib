# Simultaneous changes of tangent coordinates

`TraceDensity.gramOf` forms \(G(X)_{ij}=\operatorname{tr}(X_i X_j)\)
for a family of square matrices over a commutative ring.
`combine X Q` forms the matrices \(\sum_j Q_{ji}X_j\). Expanding
the sums and using linearity of trace gives
\[
 G(\operatorname{combine}(X,Q))=Q^{\mathsf T}G(X)Q.
\]
The determinant acquires a factor \(\det(Q)^2\). Conjugating every
matrix in a family by the same unit preserves its Gram matrix by
cyclicity of trace. Applying a scalar extension to the matrices
commutes with forming \(G\).

For families over a field \(K\), `RelatedBy Q X Y` requires that over
a commutative \(K\)-algebra \(R\), a simultaneous conjugate of \(X\)
equals the family obtained by combining \(Y\) with \(Q\). Suppose this
holds both for \(X,Y\) and for \(X',Y'\) with the same \(Q\). The
second pair may use another matrix size and another conjugator.
In each case the determinant formula over \(R\) has the same factor
\(\det(Q)^2\). For nontrivial \(R\), injectivity of the scalar map
therefore yields `RelatedBy.cross_det` over \(K\),
\[
 \det G(X)\det G(Y')=\det G(X')\det G(Y).
\]
Cross multiplication needs no invertibility hypothesis on \(Q\).

These computations isolate the linear algebra for comparing the
trace pairings of two matrix representations. For a chart from
`AdelicTransport`, the Gram matrix of its tangent family is the chart
Gram matrix by definition. `Chart.gramOf_det_linear` applies the
determinant formula to recombination by the standard matrix of a
linear endomorphism of the parameter space.
