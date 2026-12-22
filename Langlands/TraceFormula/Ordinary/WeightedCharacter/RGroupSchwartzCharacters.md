# Constituent characters and the invariant quotient

`RGroup.SchwartzCharactersStatement` is a central Schwartz space form of
the expansion and inversion in Arthur, *On elliptic tempered characters*,
Acta Math. 171 (1993), §2, pp. 87–88, (2.3)–(2.4). The assertion about
the quotient is a consequence of these formulas and the definition of
`InvariantSchwartz`.

Use the assumptions of `RGroup.SchwartzStatement`, including the
intertwining basis for the finite cover \(E\), a packet \(q\), and
`SchwartzData` for the unitary representation \(\rho\). For each \(r\in E\)
there is a continuous linear functional \(L_r\) on the central Schwartz
space. If \(F\) is a continuous compactly supported lift of \(f\) under
central projection, then \(R(r)\rho(F)\) is trace class and
\[
  L_r(f)=\operatorname{tr}(R(r)\rho(F)).
\]

For each irreducible label \(a\) of central character \(\chi\), the packet
constituent \(q_a\) is traceable on every such lift. There is exactly one
continuous linear functional agreeing there with the character of \(q_a\).
It is
\[
  \theta_a=\frac{1}{|E|}\sum_{r\in E}\operatorname{tr}(a(r))L_r.
\]

Let \(\Theta\) be a family of continuous linear functionals indexed by \(P\)
and \(\pi\) a map from the labels into \(P\) such that \(\Theta_{\pi(a)}\)
agrees with the character of \(q_a\) on all these lifts. Write \(p_\Theta\)
for the projection modulo the common kernel of the family. On **every**
Schwartz test the twisted trace satisfies
\[
  L_r = \operatorname{virtualEval}_\Theta
     \left(\sum_a\operatorname{tr}(a(r^{-1}))[\pi(a)]\right)\circ p_\Theta.
\]
This includes the family \(\theta\) itself with the identity map on labels.
The operator trace assertions are restricted to compact lifts. The
statement does not require an integrated trace class operator on an
arbitrary Schwartz test.
