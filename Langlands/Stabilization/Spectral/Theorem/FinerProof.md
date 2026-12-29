# Proof of the finer spectral decomposition

`finer` proves `FinerStatement`, the character selection of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.8.2, pp. 1243–1244, from the trace identity of X.8.1. Fix the pair
\((\nu,c^V)\), a test \(f\) with the outside unit, and a sharp character
\(\xi\) unramified outside the level. In Lean `places V` adds the infinite
places to the finite places in \(V\). The argument uses `PairTransfer`
for the action on tests, density and the realization of each grouped
stable trace by a continuous linear form.

## Covariance of the stable forms

For each \(j\in E(V)\), `E.level` puts its ramification inside the level.
`raiseLevel` then regards its character \(\psi_j\) as a member of
`A.C (places V)` with the same adelic homomorphism. Values assigned to
\(\psi_j\) outside \(E(V)\) never enter the sum.

For the form \(L_j\), `tensor_action` first proves
\[
 L_j(T(y)b)=\psi_j(y)^{-1} L_j(b)
\]
when \(y\) is integral off the level and \(b\) is a pure tensor.
`integral_induction` starts at the outside compact, where the tensor is
fixed and the character is trivial. In the induction step `T.commute`
moves the new single-place action next to the tensor. `B.equivariant`
expresses the result as a pure tensor, so the induction hypothesis applies.
`EndoscopicCharacter.FactorsThrough.covariance` supplies the inverse local
character for that single action.

Take \(y\) to be `atLevel A x`, the extension of the displayed element
\(x\) by one. `eval_restrict` computes its character as the displayed
product \(\psi_{j,V}(x)\). The difference between the two sides of the
identity is a continuous linear form in \(b\). Its closed kernel contains
the span of pure tensors and therefore, by `dense`, the class of \(f\).
`PairTransfer.action` identifies the translated class, proving `covariance`.

## The two normalized means

Write \(D(f)\) for the discrete trace at the fixed pair and parameter zero,
\(a_j\) for `E.weight j`, and \(S_j(g)\) for `stableValue` on a matching
family \(g\). Under `E.Inputs N`, `adelicPairTrace` provides matching
families for both \(f\) and each translate \(xf\). Apply `E.TraceIdentity P`
to \(xf\), then use `PairTransfer.comparison` on each side of covariance.
The result in `formula` is
\[
 \xi_V(x)D(xf)=\sum_{j\in E(V)}
   \frac{\xi_V(x)}{\psi_{j,V}(x)}\,a_j S_j(g).
\]
Every ratio depends only on the class of \(x\) in `HV` by `ratio_class`.
At the identity the right hand side equals \(D(f)\) by the trace identity
for \(f\). Thus on the kernel \(D(xf)=\xi_V(x)^{-1}D(f)\).

Surjectivity gives sections of both quotient maps. Let \(t\) be any
section for \(H_V=\texttt{HV}\) and \(s\) any section for the printed
quotient \(Q=\texttt{LocalQuotient}\). Then
\[
 \frac{1}{|Q|}\sum_{q\in Q}\xi_V(s(q))D(s(q)f)
 =\frac{1}{|H_V|}\sum_{h\in H_V}\xi_V(t(h))D(t(h)f)
 =\sum_{\substack{j\in E(V)\\ \psi_j=\xi}} a_j S_j(g).
\]
Lean proves the second equality first. Interchanging the finite sums over
\(H_V\) and \(E(V)\) permits `mean_ratio` to compute each normalized inner
sum. Largeness ensures that the filter in `selected` compares characters
on the full adelic group. The weights and the sums over source pairs inside
\(S_j(g)\) remain unchanged. Finally `mean_comparison` gives the first
equality because the character-weighted translated trace is constant on
fibres of the map to \(H_V\).
