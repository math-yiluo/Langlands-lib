# Spectral conditions for pulled-back tests on Weil-restricted GL_n

This module checks two spectral conditions for test functions on the Weil
restriction \(W = \mathrm{Res}_{L/K}\mathrm{GL}_{r+1}\) that are pulled back
from \(\mathrm{GL}_{r+1}(\mathbb{A}_L)\). The simple twisted trace formula
assumes both of them:

1. the cuspidal integrated operator of the pullback of an upper adelic
   tensor is Hilbert–Schmidt;
2. if the upper finite factor is cuspidal at one finite place of \(L\),
   then every two-sided translate of every proper rational parabolic radical
   of \(W\) integrates the pullback to zero. The integrated action on \(L^2\)
   then has cuspidal range.

Throughout, \(\Phi\) is the adelic comparison `cyclicWeilAdelicMap K L (r + 1)`
from the adelic points of \(W\) to \(\mathrm{GL}_{r+1}(\mathbb{A}_L)\). The
Library's `ambientEquiv K L (weilIso K L r)` sends the adelic points of \(W\)
to the adelic points of the group scheme \(\mathrm{GL}_{r+1}\) over \(L\).
`GeneralLinearGroupPoints.adelicHomeomorph L (r + 1)` identifies the latter
with \(\mathrm{GL}_{r+1}(\mathbb{A}_L)\).

## Hilbert–Schmidt operators under intertwining

`isHilbertSchmidt_of_haar_intertwining` is the Hilbert–Schmidt analogue of
the compactness transport used in `WeilCuspidalSpectralTransport`. Its
hypotheses are:

- a topological group isomorphism \(a : B \to A\) of locally compact groups;
- a continuous linear equivalence \(U : X \to Y\) of complex Hilbert spaces;
- families of operators \(\rho\) on \(X\) and \(\pi\) on \(Y\) with
  \(U\rho(a(b)) = \pi(b)U\);
- regular Haar measures \(m_A, m_B\).

Let \(R = \int f(a^{-1}t)\rho(t)\,dm_A(t)\) and
\(T = \int f(t)\pi(t)\,dm_B(t)\). If \(R\) is Hilbert–Schmidt, then so is
\(T\). The image of \(m_B\) under \(a\) is \(c \cdot m_A\), where \(c\) is
the Haar scalar factor. Changing variables gives \(T = c\,URU^{-1}\). The
Library's Hilbert–Schmidt ideal lemmas `isHilbertSchmidt_precomp`,
`isHilbertSchmidt_postcomp` and `isHilbertSchmidt_smul` then apply.

`fullAEL2CuspidalIntegratedAction_isHilbertSchmidt_transport` works for a
general Weil restriction \(w : H \cong \mathrm{Res}_{L/K} G\) whose ambient
equivalence carries the positive image of one central split torus onto the
positive image of another. Let \(f\) be a test on the adelic points of
\(H\), and let \(g = f \circ (\text{ambient equivalence})^{-1}\) on the
adelic points of \(G\). If the cuspidal integrated operator of \(g\) is
Hilbert–Schmidt, then so is that of \(f\). The proof applies the previous
lemma to the Library's cuspidal space comparison `cuspidalEquiv` and its
intertwining property `cuspidalEquiv_rightAction`.

`cyclicAdelicTensor_isHilbertSchmidt` specializes to
\(H = W\), \(G = \mathrm{GL}_{r+1}\) over \(L\), with the scalar torus of
\(\mathrm{GL}_{r+1}\) and the inputs `map_positiveImage` and
`normOneHaar_rightInvariant`. The test is
`cyclicAdelicTensor K L (r + 1) a b`, the pullback along \(\Phi\) of the
tensor of a smooth compactly supported archimedean kernel \(a\) and a
compact finite test \(b\). The upper Hilbert–Schmidt input is
`generalLinearTensorCuspidalHilbertSchmidt_of_pos`. The two functions match
by `cyclicAdelicTensor_apply` and `cyclicWeilAdelicMap_eq_ambientEquiv`. The
second lemma restates the Library identity `matrixPoint_eq`: \(\Phi\) is the
ambient equivalence followed by the matrix homeomorphism.

## Vanishing of radical integrals

Let \(S\) be a finite set of finite places of \(L\), \(F\) a family of local
Schwartz–Bruhat functions, \(v \in S\) a place where \(F_v\) has vanishing
constant terms, and \(c\) any function on
\(\mathrm{GL}_{r+1}(L_\infty)\). `archimedeanFiniteTensor_twoBlock_vanishing`
says that
\[
\int_{Z} \bigl(c \otimes F_S\bigr)\Bigl(x\,
  \iota_v\begin{pmatrix} 1 & Z \\ 0 & 1\end{pmatrix} y\Bigr)\,d\nu(Z) = 0
\]
for every additive Haar measure \(\nu\) on the \(p \times q\) matrices over
\(L_v\) with \(p + q = n\), \(p, q > 0\), and all adelic \(x, y\). Here
\(F_S\) is `GlobalizationTensor.finiteTest`. The unipotent element has
trivial archimedean component, so the archimedean factor
\(c((xy)_\infty)\) comes out of the integral. The rest is the Library's
`GlobalizationTensor.finiteTest_twoBlock_vanishing`.

`cyclicWeil_radicalIntegral_eq_zero` passes such vanishing to \(W\). Let
\(f\) be compactly supported and continuous on the adelic points of \(W\)
with \(f = F \circ \Phi\). Suppose every two-sided translate of every
two-block unipotent radical at \(v\) integrates \(F\) to zero. Then for every
proper rational parabolic \(Q\) of \(W\) and all \(x, y\),
\[
\int f(x\,m\,y)\,d\mu_Q(m) = 0 .
\]
Here \(\mu_Q\) is `properParabolicHaarMeasure`, the Haar measure on the
adelic points of the radical normalized to mass one on its rational
quotient. The proof has four steps.

- `exists_upper_parabolicRadical` gives a proper rational parabolic \(P\)
  of \(\mathrm{GL}_{r+1}\) over \(L\). Its radical corresponds to that of
  \(Q\), and `weilRadicalAdelicEquiv` identifies their adelic points.
- `generalLinearRadicalIntegralVanishing` gives the vanishing for \(F\)
  along translates of the radical of \(P\), with its normalized measure.
- The normalizer of that measure is nonzero, since the normalized quotient
  measure `properParabolicQuotientMeasure` is a probability measure. It is
  finite by `AdelicSubgroupPoints.quotientMassNormalizer_ne_top`. So the
  integral against the unnormalized Haar measure also vanishes.
- The image of the Haar measure of the radical of \(Q\) is a constant
  multiple of the Haar measure of the radical of \(P\). Changing variables
  gives the result.

`cyclicWeil_radicalIntegral_eq_zero_of_tensor` combines the two lemmas for
\(f = (c \otimes F_S) \circ \Phi\) with \(F_v\) cuspidal.
`cyclicWeil_integratedAction_mem_cuspidal_of_tensor` then applies the
Library's `groupSchemeCuspidalImage`. For every \(\varphi\) in \(L^2\) of the
positive rational quotient, the integrated action
`haarQuotientL2IntegratedAction` of such an integrable \(f\) lies in the
cuspidal subspace `fullAEL2CuspidalSubmodule`.

## Origin

These are the two analytic hypotheses on the convolution factors in the
Library's simple twisted trace formula
`GeneralLinearRationalEllipticTwistedTraceFormulaStatement`. Each factor
must have a Hilbert–Schmidt cuspidal operator, and the second factor must
integrate to zero over every two-sided translate of each proper parabolic
radical. The proofs derive them for the Weil restriction from the
corresponding results for \(\mathrm{GL}_{r+1}\) over \(L\) in the
Library, using the comparisons of adelic points, cuspidal spaces and
parabolic radicals.
