# Separating the split contribution for SL₂

Let $M$ be the diagonal torus, $Q=G/M$, and $s$ the positive logarithmic step of a uniformizer. For $q\in Q$ represented by $x$, put
$$
 w(q)=\frac{H_{\bar B}(x^{-1})-H_B(x^{-1})}{s}.
$$
This is `scaledWidth`, given by `quotientWidth` in lattice units. With $s^{-1}dT$ on the height line the volume weight on two copies equals $w(q_1)+w(q_2)$ by `volumeWeight_smul_volume`. This rank-one identity is the source of the splitting below.

For a real weight $a$ define `singleOrbital` by
$$
 O_a f(t)= |D(t)|^{1/2}\int_Q f(xtx^{-1})a(q)\,dq.
$$
The integral uses the total Bochner integral convention. `measurable_singleOrbital` gives measurability in $t$ for continuous $a,f$ and s-finite quotient measure. The product integral formula and the real square root identity give `singleOrbital_mul_conj`, which represents $O_a f(t)\overline{O_b g(t)}$ as a single integral on $Q^2$.

The convergence and expansion results use the locally compact ultrametric field hypotheses, Haar measures on $G,M$ with norm-one torus mass one, and a Weil quotient measure. For Cartan Schwartz tests and continuous weights satisfying $|a(q_1)b(q_2)|\le 1+w(q_1)+w(q_2)$, `singleOrbital_pairing` proves absolute integrability of the joint density and the paired orbital integrals, and evaluates their integrals by Fubini. This follows from `continuousDensity_split_multiplier`. The case $a=b=1$, $f=g$ gives `memLp_singleOrbital`, square integrability of the ordinary normalized orbital integral on $M$.

The mixed cases $(w,1)$ and $(1,w)$ satisfy the bound by nonnegativity. `volumeOrbital_pairings` separates their two absolutely convergent contributions. On spherical Schwartz tests `kernelDistribution_pairings` therefore evaluates the regularized kernel limit at $f\otimes\overline g$ as
$$
 J_{\mathrm{ell}}(f,g)-\tfrac12\left(
 \int_M O_w f\,\overline{O_1 g}\,dt+
 \int_M O_1 f\,\overline{O_w g}\,dt\right).
$$
`kernelDistribution_eq_elliptic` shows that only the elliptic term remains if both ordinary normalized orbital integrals vanish almost everywhere.
