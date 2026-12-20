# Fourier domination for a separated height test

`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TensorFourierInputStatement`
states a sufficient condition for `FourierInput` in `ProperLevi.Normalized`.
It applies to a closed subspace of any dimension, for example the closed span
of selected isotypic parts. It requires trace class on that whole subspace.

## Statement

Let \(G\) be a group with a measurable space and an s-finite measure \(\mu\).
Let \(\rho\) be a norm-preserving complex representation on a Hilbert space \(H\)
whose orbit maps are almost everywhere strongly measurable for \(\mu\).
Fix a bounded complex linear operator \(U\) on \(H\), a complete complex
subspace \(W\) with Hilbert basis \((e_j)\), and \(f\in L^1(G,\mu)\) given
as a function. Write \(C_W(A)=P_W A|_W\) for orthogonal compression and put
\[
T=C_W(\rho(f)U),\qquad \rho(f)y=\int_G f(g)\rho(g)y\,d\mu(g).
\]
Assume \(T\) is trace class. No invariance of \(W\) under \(U\) or \(\rho\)
is required.

Let \(V\) be a finite-dimensional real inner product space with its Borel
structure and Euclidean volume. Take \(b:V\to\mathbb C\) continuous at zero,
with \(b,\widehat b\) integrable. Use the same volume on the frequency space
and `Real.fourierChar` with argument \(-\langle a,p\rangle\). Define
\[
F(g,a)=f(g)b(a),\qquad
A_p=\rho(\widehat F(p,\cdot))U,\qquad t(p)=\operatorname{tr} C_W(A_p),
\]
where the transform acts only on \(a\). The conclusion gives joint integrability
of \(\widehat F\), almost everywhere continuity of the height slices at zero
and `FourierInput` for \(F\). The product integrability of \(F\) itself is
supplied by `hf.mul_prod hb`. In particular the compressions at every frequency
and for the slice \(F(\cdot,0)\) are trace class, and
\[
\sum_j \int_V |\langle e_j,A_p e_j\rangle|\,dp < \infty .
\]
It also gives integrability of \(t\) and the two normalizations
\[
\int_V t(p)\,dp=b(0)\operatorname{tr}T,\qquad
t(0)=\left(\int_V b(a)\,da\right)\operatorname{tr}T.
\]
Thus recovering the original trace by integrating over frequency uses \(b(0)=1\).
Recovering it by evaluating at frequency zero uses \(\int b=1\).

## Origin and scope

This internal statement combines the separated test calculation of
`TwistedDiscrete.SelectionFourierCoefficient` with the absolute diagonal
summability in `Langlands.Analysis.OperatorTraceProof`. In particular,
`heightTwistedOperator_mul` gives \(C_W(A_p)=\widehat b(p)T\). This suggests
factoring each diagonal integral into \(\|\widehat b\|_1\) times the absolute
diagonal entry of \(T\) and applying `operatorTraceBasis`. Scalar Fourier
inversion at zero and `fourier_zero` then give the two distinct scalars above.
This route needs no countability assumption on the basis.

The statement concerns the product measure \(\mu\otimes da\). Applying it to
an adelic trace requires a measure comparison, an identification of the
height character, and a trace-class estimate for \(T\). It gives no extension
from separated tests to arbitrary tests.
