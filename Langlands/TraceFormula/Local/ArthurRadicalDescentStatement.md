# Descent to the radical and the Levi unipotent orbit

`ArthurRadicalDescentStatement` combines the finite reduction in
`ArthurFiniteDescentStatement` with the radical formula in
`ArthurMiddleRadicalStatement`. It concerns the terms of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2 (2), pp. 185–186. The choice of variables follows Arthur,
*The local behaviour of weighted orbital integrals*, §6, pp. 250–252,
after (6.2), with one place and \(Q=G\). The finite sum absorbs both the
outer quotient and the compact factor of the middle quotient.

Take the hypotheses of `ArthurFiniteDescentStatement`. In particular,
\(F\) is a nonarchimedean local field of characteristic zero in `Type`,
the groups are affine and locally of finite type, `ArthurData` satisfies
`HasAdjointWeights`, and the correction coroot projections lie in the
corresponding root lines. Fix Jordan data for \(p=us\) in the Levi, a
centralizer model for \(p\), and orbit measure data for the given ambient
Haar measure. With group and twisted embeddings \(i,j\), write
\[
 Z=i(M_p(F)),\quad H=i(M_s(F)),\quad K=G_{j(s)}(F),\quad
 U=K\cap U_P(F),
\]
using the neutral centralizers and the original base parabolic radical.
Then \(Z\le H\), and there are a two-sided Haar measure on \(H\), orbit
measure data on \(Z\backslash H\) preserving the prescribed Haar measure
on \(Z\) under the subgroup identification, and a measurable section of
that quotient. The subgroup \(U\) is closed in \(K\).

The approach filter at one off the root walls is nontrivial. There are
nonzero restricted roots \(\alpha_k\), counted with multiplicities, and
a function \(q\) as in `ArthurFiniteDescentStatement`. The number of
roots is the ambient minus Levi dimension of the fixed spaces of the
twisted adjoint differentials at \(j(s),s\). The sum of the projected
Arthur vectors for indivisible correction roots above \(\xi\) is
\(q(\xi)\xi\). Use the corresponding factors \(d(t), c_L(t)\) of that
statement, respectively the square root of the absolute root product
and the sum of Gram volumes times products of logarithms with coefficients
\(q(\xi)/2\).

For every left Haar measure \(dn\) on \(U\), continuous complex character
\(\omega\) and Schwartz–Bruhat test \(f\), there are a finite list of
\(y_j\in G(F)\) and positive real masses \(m_j\). The following holds for
all sufficiently small perturbations off the root walls, uniformly over
measurable sections \(h(v)\) of \(Z\backslash H\). Put
\(b=i(X.\mathrm{cen}(t))\), \(u_0=i(u)\), and
\[
 W(n,y)=\omega(ny)\sum_L c_L(t) X.\mathrm{weight}(L,ny),
\]
\[
 V(v,n,y)=\omega(h(v)) f\left(\operatorname{conj}_y
   \left(n^{-1} b h(v)^{-1} u_0 h(v)n\,j(s)\right)\right)
\]
when \(\omega\) is trivial on \(Z\), setting \(V=0\) otherwise. Conjugation
uses the ambient twist. The inner function \(V\) is integrable in \(v\)
for every \(n,y\), and \(WV\) is jointly integrable in \((n,v)\) at each
\(y_j\). With \(d\nu_1\) the quotient measure on \(Z\backslash H\),
\[
 X.\mathrm{arthurSum}(t)= d(t)D(j(s))^{1/2}
  \sum_j m_j\int_U W(n,y_j)
   \left(\int_{Z\backslash H} V(v,n,y_j)\,d\nu_1(v)\right)dn.
\]

The reduction uses right invariance on \(Z\backslash H\) to absorb a
change of middle representative, then local constancy to sample the
compact density. It precedes the change of variables on the radical and
makes no assertion of convergence at the singular element.
