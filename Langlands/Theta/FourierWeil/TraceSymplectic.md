# The symplectic space under restriction of scalars

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.8, Lemma A.8.8, p. 94, uses the symplectic group inclusion for a finite separable extension. This module gives the linear algebra for that inclusion and its compatibility with the graphs in Appendix A.3, Lemma A.3.3, p. 78.

For \(K/k\) and a \(K\)-bilinear pairing \(\eta\) on \(V\), `tracePairing k η` takes the field trace of the value on the same vectors. Alternation is preserved and the trace commutes with forming \((-\eta)\oplus\eta\). The homomorphism `traceIsometry` restricts an isometry to a \(k\)-linear automorphism without changing its values. Its injectivity follows by evaluation, and the graphs and translated subspaces are the restrictions of the original ones.

For finite separable \(K/k\), the trace pairing is nondegenerate whenever \(\eta\) is. Also the orthogonal of the restriction of any \(K\)-subspace is the restriction of its orthogonal. In either argument, testing against all \(K\)-multiples of a vector makes the trace of every multiple of the pairing value vanish. Nondegeneracy of the field trace form then makes the pairing value zero. Thus `IsLagrangian.trace` transports self-orthogonality. These facts hold without a dimension restriction on \(V\).
