# Smoothing moments of finite tensor tests on cuspidal summands of `GL_n`

Let \(K\) be a number field with compact adele quotient, \(G = GL_{r+1}\) over \(K\), and
\(S\) the full almost-everywhere cuspidal subspace of \(L^2\) of the positive rational
quotient of \(G(\mathbb A_K)\) (`fullAEL2CuspidalSubmodule`). It is defined for
central split torus data \(i : Z \to G\), with \(Z\) identified with a split torus, such that
restriction of rational characters along \(i\) is injective with finite-index image, and
the canonical Haar measure on the norm-one subgroup right invariant.
Fix Haar measures \(m_\infty\), \(m_f\), \(m\) on the archimedean, finite and full adelic
points, with \(m\) the image of \(m_\infty \times m_f\) under the product splitting
(`hProduct`). Fix a continuous compactly supported archimedean function \(f_\infty\). Let
\(R(g, k)\) be `adelicSmoothingAction`, the integrated action on \(S\) of the
\((k+1)\)-fold convolution of \(f_\infty\) (`positiveConvolutionPower`, equal to
\(f_\infty\) at \(k = 0\)) tensored with a finite test \(g\).

## Tests and level

Let \(s\) be a finite set of finite places and \(v \in s\). Let \(F\) be a p-adic field and
\(e_F : K_v \to F\) a ring isomorphism that is continuous with continuous inverse. Write
\(\varepsilon = \) `localFieldGL`, the induced topological group isomorphism
\(GL_{r+1}(K_v) \to GL_{r+1}(F)\), and
\(\kappa = \) `localPlaceFieldEquiv` on the points of the group scheme at \(v\).

- `placeTensorTest K r s v F eF heF heF' f h` is the finite tensor test
  `GlobalizationTensor.finiteSchwartzTest` with local factor \(h \circ \varepsilon\) at \(v\) and the
  given factors \(f_w\) at the other places of \(s\). It is read on the actual finite adelic
  points through `GeneralLinearGroupPoints.finiteHomeomorph`.
- `placeTensorLevel K r s U` is the pullback of `GlobalizationTensor.finiteLevel` for open
  subgroups \(U_w\) of \(GL_{r+1}(K_w)\). It is compact when every \(U_w\) is
  (`isCompact_placeTensorLevel`).

`placeTensorTest_finite` shows that at the finite part of an adelic point \(x\) the test
is \(h(\kappa(x_v))\) times the complement `GlobalizationTensor.finiteComplement`, read at
the finite part of \(x\). `finiteComplement_finite_mul_ofPlace` and `infinite_ofPlace` show
that right multiplication by a point inserted at \(v\) changes neither the complement nor
the archimedean component. `placeTensorTest_mul_of_mem` shows that the test is right
invariant under the level when the local factors are.

## Statement

`GeneralLinearTensorSmoothingMomentsStatement` assumes two Library statements,
`GeneralLinearCuspidalSummandRealizationStatement` and
`GeneralLinearCuspidalLocalComponentTraceStatement`. It also assumes that the local
factors \(f_w\), \(w \ne v\), are right invariant under \(U_w\) and that the fixed-level
smoothing operator
\[
  T' = R\bigl(\operatorname{vol}(U)^{-1}\mathbf 1_{U}, 0\bigr), \qquad U = \text{`placeTensorLevel K r s U`},
\]
is trace class.

Let \(P\) be a nonzero complete subspace of \(S\), invariant under right translation, with
no closed invariant subspaces other than \(0\) and \(P\). The conclusion supplies an
irreducible admissible representation \(A\) of \(GL_{r+1}(F)\), generic for a nontrivial
unitary additive character, and a sequence \(C(k)\). Let \(h\) be a Schwartz–Bruhat
function on \(GL_{r+1}(F)\), right invariant under \(\varepsilon(U_v)\), and let
\(k \ge 0\). Then
\[
  \operatorname{tr}\bigl(P\,R(g_h, 0)\,T'^{\,k+1}\,P\bigr) = \operatorname{tr} A(h)\cdot C(k),
\]
where \(g_h\) is `placeTensorTest K r s v F eF heF heF' f h`, the compression is
`summandCompression P`, and \(\operatorname{tr} A(h)\) is the distribution character for
`sphericalHaar F r`. Neither \(A\) nor \(C\) depends on \(h\).

## Proof

`generalLinearSummandLocalFactor` gives \(A\) and a functional \(C_0\) of exterior tests
for the summand \(P\). Put \(C(k) = C_0(f^w_k)\), where
\[
  f^w_k(x) = f_\infty^{*(k+2)}(x_\infty)\cdot c(x_f)
\]
and \(c\) is the complement at \(v\) read on finite parts.

The test \(g_h\) is right invariant under the level. `adelicFixedLevelSmoothingPowers`,
applied with the identity operator, gives
\(R(g_h, 0)\,T'^{\,k+1} = R(g_h, k+1)\). By `placeTensorTest_finite`, the weight of
\(R(g_h, k+1)\) is the function \(x \mapsto h(\kappa(x_v))\,f^w_k(x)\). The function
\(f^w_k\) is invariant under insertion at \(v\). The integrated action depends only on the
function, so \(R(g_h, k+1)\) is the integrated action of this factored test. Powers of
the trace-class operator \(T'\), their products with bounded operators and their
compressions are trace class (`isTraceClass_postcomp`, `isTraceClass_compression`). The
local factor theorem then gives the trace.

Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace
formula* (1989), Chapter 1, §4, printed pp. 43–45, motivates this statement. Their
comparison of the trace formulas matches split tensors by ordered convolution at a split
place, separates the contributions by archimedean component and then uses finiteness at a
fixed compact open level. Their test functions transform by a central character and have
compact support modulo the center. The smoothing powers here are internal operator
identities for a smoothing approach to the same comparison, on compactly supported tests
acting on the positive rational quotient; they are not taken from the cited pages. The
argument is an internal combination of the cited Library results.

Source ID `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
