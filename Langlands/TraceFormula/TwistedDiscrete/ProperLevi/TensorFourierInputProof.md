# Fourier domination and trace values for a separated height test

`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.tensorFourierInput` proves
[`TensorFourierInputStatement`](TensorFourierInputStatement.md). The argument
combines the split test identities in
[`SelectionFourierCoefficient`](../SelectionFourierCoefficient.md) with the
basis and linearity laws in
[`OperatorTraceProof`](../../../Analysis/OperatorTraceProof.md).

## Scaling the compression

Write \(C_W(A)=P_W A|_W\) for orthogonal compression to the complete subspace
\(W\), and assume that \(T=C_W(\rho(f)U)\) is trace class. For
\(F(g,a)=f(g)b(a)\), `heightFourier_mul` gives
\(\widehat F(p,g)=\widehat b(p)f(g)\). Applying `Integrable.mul_prod` to
\(f\) and each of \(b,\widehat b\) gives both product integrability claims.
Every slice \(F(g,\cdot)\) is continuous at zero since \(b\) is.

Let \(A_p=\rho(\widehat F(p,\cdot))U\). By `heightTwistedOperator_mul` and
linearity of composition and projection,
\[
A_p=\widehat b(p)\rho(f)U,\qquad C_W(A_p)=\widehat b(p)T.
\]
For the height-zero slice, `integratedOperator_apply` writes its action on
\(y\) as the integral of \(f(g)b(0)\rho(g)y\). Taking the constant \(b(0)\)
out of this integral gives \(\rho(F(\cdot,0))=b(0)\rho(f)\). Thus the
compression after composing with \(U\) is \(b(0)T\). By `isTraceClass_smul`
both the slice compression and every frequency compression are trace class.
The argument uses only bounded complex linearity of \(U\) and requires no
invariance of \(W\).

## Absolute summability in the supplied basis

For each vector \(e_j\) in the given Hilbert basis, let
\(d_j=\langle e_j,T e_j\rangle_W\). The lemma `inner_summandCompression`
identifies this with \(\langle e_j,\rho(f)U e_j\rangle_H\). Linearity in the
second argument now gives
\[
\int_V |\langle e_j,A_p e_j\rangle_H|\,dp
= \int_V |\widehat b(p)|\,|d_j|\,dp
= \left(\int_V |\widehat b(p)|\,dp\right)|d_j|.
\]
The first conclusion of `operatorTraceBasis` gives summability of the family
\((|d_j|)_j\) over the full basis index type. Multiplying this summable family
by the finite constant \(\|\widehat b\|_1\) proves the last condition of
[`FourierInput`](Normalized.md). This step works for arbitrary index types
and involves no exchange of the integral with a series.

## The two trace values

By `operatorTrace_smul`, \(t(p)=\widehat b(p)\operatorname{tr}T\) at every
\(p\), so \(t\) is integrable. Since \(b,\widehat b\) are integrable and
\(b\) is continuous at zero, `Integrable.fourierInv_fourier_eq` gives
\(\mathcal F^{-1}(\widehat b)(0)=b(0)\). By
`Real.fourierInv_eq_fourier_neg` and `fourier_zero`, the left side is
\(\int_V \widehat b(p)\,dp\). Applying `fourier_zero` also to \(b\) gives
\[
\int_V t(p)\,dp=b(0)\operatorname{tr}T,\qquad
 t(0)=\left(\int_V b(a)\,da\right)\operatorname{tr}T.
\]
Neither scalar is assumed to be one.
