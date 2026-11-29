# Twisted smoothing moments of factored tests on cuspidal summands of `Res_{L/K} GL_n`

Let \(L/K\) be a finite extension of number fields such that the adele quotient of \(L\)
is compact. Let \(\sigma_K \in \operatorname{Aut}(L/K)\) and let
\(W = \operatorname{Res}_{L/K} GL_{r+1}\) (`weilGroup K L GLᵣ`), with
central split torus data \(i : Z \to W\), with \(Z\) identified with a split torus, such that
restriction of rational characters along \(i\) is injective with finite-index image, and
the canonical Haar measure on the norm-one subgroup right invariant. Let \(S\) be the full almost-everywhere cuspidal subspace
of \(L^2\) of the positive rational quotient of \(W(\mathbb A_K)\). Let \(\Theta\) be the
automorphism of \(W(\mathbb A_K)\) induced by \(\sigma_K\) and \(I_\Theta\) its twisting
operator on \(L^2\).

Fix Haar measures \(m_\infty\), \(m_f\), \(m\) on the archimedean, finite and full adelic
points of \(W\), with \(m\) the image of \(m_\infty \times m_f\) under the splitting. Fix a
continuous compactly supported archimedean function \(f_\infty\) and a compact open
subgroup \(K_\ell\) of the finite adelic points. Write \(R(g, k)\) for the cuspidal and
\(R_2(g, k)\) for the quotient `L²` smoothing action of a finite test \(g\) with the
\((k+1)\)-fold archimedean convolution of \(f_\infty\) (`positiveConvolutionPower`, equal to
\(f_\infty\) at \(k = 0\)), and \(T = R(\operatorname{vol}(K_\ell)^{-1}
\mathbf 1_{K_\ell}, 0)\).

At a finite place \(v\) of \(K\), let \(E\) be a p-adic field over another p-adic field
\(F\), and \(\sigma \in \operatorname{Aut}_F(E)\). Let \(e_E\) be a ring isomorphism from
the local algebra \(K_v \otimes_K L\) onto \(E\), continuous with continuous inverse,
intertwining \(\sigma_v\) (`localGalois`) with \(\sigma\). Let \(\kappa\) be the induced
isomorphism of the \(GL_{r+1}\) groups and \(g_v\) the \(v\)-component of an adelic
point, read through `localPointsEquiv`.

## Statement

`WeilTensorSmoothingMomentsStatement` assumes two Library statements,
`WeilGeneralLinearCuspidalSummandRealizationStatement` and
`WeilGeneralLinearCuspidalLocalTwistedTraceStatement`. It assumes that \(\Theta\) preserves
the positive rational subgroup, the quotient measure and \(m\), that the smoothing weight is
\(\Theta\)-invariant, and that \(T\) is trace class.

It concerns a family of finite tests \(g_x\), \(x \in X\), right invariant under
\(K_\ell\), with local tests \(t_x\) on \(GL_{r+1}(E)\) and one function \(c\) on the
finite adelic points. The tests satisfy
\[
  g_x(a_f) = t_x(\kappa(a_v))\, c(a_f), \qquad c\bigl((a\,\iota_v(z))_f\bigr) = c(a_f),
\]
where \(\iota_v\) is `ofPlace` at \(v\). Let \(P\) be a nonzero complete subspace of \(S\),
invariant under right translation, with no closed invariant subspaces other than \(0\) and
\(P\), and mapped into itself by \(I_\Theta\).

The conclusion supplies three things:

- an irreducible admissible representation \(A\) of \(GL_{r+1}(E)\), generic for a nontrivial
  unitary additive character;
- an isomorphism \(B\) of \(A\) onto \(A^\sigma\);
- a sequence \(C(k)\).

Write \(A_x = P_S\,R_2(g_x, 0)\,I_\Theta\,\iota_S\). For every \(x\) and \(k \ge 0\),
\[
  \operatorname{tr}\bigl(P\,A_x T^{k+1} P\bigr) =
    \operatorname{tr}\bigl(A(t_x) \circ B\bigr)\cdot C(k),
\]
with the twisted distribution for `sphericalHaar E r`. Neither \(A\), \(B\) nor \(C\)
depends on \(x\).

## Proof

`weilSummandLocalFactor` gives \(A\), \(B\) and a functional \(C_0\) of exterior tests for
the summand \(P\). Put \(C(k) = C_0(f^w_k)\), where
\(f^w_k(a) = f_\infty^{*(k+2)}(a_\infty)\,c(a_f)\).

`QuotientL2FixedLevelSmoothing` supplies three identities: the inclusion of \(S\)
intertwines \(T^{k+1}\) with the \((k+1)\)-st power of the quotient `L²` smoothing
operator \(T_2\); \(I_\Theta\) commutes with \(T_2\) for the invariant weight; and
\(R_2(g_x, 0)\,I_\Theta\,T_2^{k+1} = R_2(g_x, k+1)\,I_\Theta\). Hence
\[
  A_x T^{k+1} = P_S\,R_2(g_x, k+1)\,I_\Theta\,\iota_S .
\]
The weight of \(R_2(g_x, k+1)\) is \(a \mapsto t_x(\kappa(a_v))\,f^w_k(a)\). A finite-place
insertion has trivial archimedean component (`AdelicGroupPoints.infinite_ofPlace_inr`), so
\(f^w_k\) is invariant under insertion at \(v\). Powers of \(T\), their products with
bounded operators and their compressions are trace class. The local factor theorem then
gives the trace.

`weilSummandLocalFactor` and this statement are elaborated in different modules, and their
Weil-restriction terms differ only in auxiliary proof constants. The private proposition
`WeilLocalFactorHere` restates the local factor statement in this module. Its proof cites
`weilSummandLocalFactor` in a section where `AdelicGroupAutomorphism.weilGroup`,
`AffineWeil.groupScheme`, `AffineWeil.unitBaseChange` and `Corepresented.groupScheme` are
locally irreducible, so unification compares their arguments. The kernel checks the proof
as usual.

Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace
formula* (1989), Chapter 1, §4, printed pp. 43–45, motivates this statement. Their
comparison of the ordinary and twisted trace formulas matches split tensors by ordered
convolution at a split place, separates the contributions by archimedean component and
then uses finiteness at a fixed compact open level. Their test functions transform by a
central character and have compact support modulo the center. The smoothing powers here
are internal operator identities for a smoothing approach to the same comparison, on
compactly supported tests acting on the positive rational quotient; they are not taken
from the cited pages. The local factors are those of Henniart–Lemaire, *Changement de base
et induction automorphe pour GLₙ en caractéristique non nulle* (2011), II.6.5, printed
pp. 121–122. The argument is an internal combination of the cited Library results.

Source IDs `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`, and
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
