# Trace class by weak integration

`Langlands.Stabilization.Spectral.sliceTraceClass` proves `SliceTraceClassStatement`.

The statement takes the trace norm bounds `TraceNormBoundsStatement` as a hypothesis. Its other inputs are the compressions \(T(p)=P_W\,\pi_{\lambda_p}(F)\,U\) of the height-twisted operators to a closed subspace \(W\) with Hilbert basis \(b\). Each \(T(p)\) is assumed trace class, and their trace norms in \(b\) are assumed to have an integrable majorant \(g\). The conclusion is `FourierInput`. It has three parts: trace class of each \(T(p)\), trace class of the compressed zero-height slice \(P_W\,\rho(F(\cdot,0))\,U\), and summability over \(j\) of \(\int|\langle b_j,\pi_{\lambda_p}(F)Ub_j\rangle|\,dp\). The first part is a hypothesis. The proof establishes the other two.

## The left modulus as a right contraction

For a bounded operator \(A\), write \(M=(AA^*)^{1/2}\) (`leftModulus`). The private lemma `modulus_factor` writes \(M=AR\) with \(\|R\|\le 1\). Its argument adapts the factorization in `Langlands.Analysis.TraceClassFiniteRankSeries`. Take \(A=MV\) with \(V\) contractive using `leftModulusFactorization`. Then \(\|Mx\|=\|A^*x\|\) and \(\langle Mx,VA^*x\rangle=\|A^*x\|^2\). Expanding the squared norm of the difference gives \(Mx=VA^*x\). Taking adjoints gives \(M=AR\) for \(R=V^*\).

## Diagonals after a contraction

For any contraction \(R\), the private lemma `diagonal_after_contraction` bounds the sum over any finite set of indices of
\[
  \int |\langle b_j,T(p)R b_j\rangle|\,dp
\]
by \(\int g\). Indeed, move the finite sum inside the integral. `operatorTraceBasis` and the trace norm bounds control the sum of absolute diagonal entries by the trace norm of \(T(p)R\), hence by that of \(T(p)\), which is at most \(g(p)\) for almost every \(p\). This proves summability even for a basis of uncountable cardinality.

## Trace class of the weak integral

If \(A\) is the weak integral of \(T\), that is \(\int\langle x,T(p)y\rangle\,dp=\langle x,Ay\rangle\) for all \(x,y\), use the contraction with \(M=AR\). Each real diagonal entry \(\operatorname{Re}\langle b_j,Mb_j\rangle\) is bounded in absolute value by the corresponding integral above. Thus `traceClass_weak_integral` obtains the summability defining trace class for \(A\).

## The zero-height slice

Finally the compression preserves matrix coefficients between vectors in the subspace. Integrability of the height-twisted orbits with weight one (`integrable_weight_smul_heightTwistedOperator`) gives integrability of those coefficients. Fourier inversion at zero (`integral_fourierChar_smul_heightTwistedOperator`) identifies the weak integral with the compression of the integrated restriction composed with \(U\). Apply the weak integral lemma for the second part of `FourierInput`. The diagonal bound with \(R=1\), rewritten by `inner_summandCompression`, gives the third part.
