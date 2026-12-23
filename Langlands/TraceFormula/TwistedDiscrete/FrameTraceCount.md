# Counting by smooth tests on short products

Let $V$ be a complex Hilbert space, $H$ a real Lie group with a locally finite Borel measure $\mu$, and $d_y$ continuous complex functions on $H$ indexed by $y\in V$. Fix a predicate $P$ and an energy condition $\mathrm{Low}(R,y)$. Assume that each compactly supported smooth test $f$ gives a trace-class operator $T_f$ on $V$ with
$$
\langle y,T_f y\rangle=\int_H f(g)d_y(g)\,d\mu(g)\qquad(P(y)).
$$
Suppose `HasSmoothFrameTests` holds for a family of curves $c$ and scale $\varepsilon$. For unit vectors satisfying both predicates, require $\operatorname{Re}d_y\ge 1/2$ on `frameBox` for $c$ at radius $\varepsilon/R$, for each $R\ge1$.

`HasSmoothFrameTests.polynomialBound` gives $C\ge0$ and $b\in\mathbb N$ such that every orthonormal family satisfying both predicates at $R$ has size at most $C R^b$, for finite index types in the lowest universe.

The proof fixes the compact chart support from the test hypothesis. For each $y$, `chartDiagonal` gives the continuous linear functional of a chart test obtained by integrating its extension against $d_y$, with evaluation formula `chartDiagonal_apply`. Indeed, on the compact inverse chart image $d_y$ is bounded, and the extended test is bounded by the zeroth seminorm and vanishes off this image. The resulting functionals satisfy `HasTraceDiagonals`. For each requested derivative order $m$ the smooth tests have seminorms through $m$ bounded by $B R^m$. Nonnegativity and the support restriction give a nonnegative real part of the integrand everywhere, and the set $K$ where the test is certified to equal one contributes at least $\mu(K)/2$. The lower bound on $R^{\dim H}\mu(K)$ therefore supplies the detection hypothesis of `HasTraceDiagonals.polynomialBound`.

This is a derived counting criterion for the spectral estimates motivated by Müller–Wakatsuki, Theorem 11.1, in particular the estimate of (11.2). The argument here uses pointwise trace class and short products, and imposes no uniform bound on the chosen operators.
