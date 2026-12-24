# Polynomial dimension bounds by compressed tests

Work in the ordinary canonical quotient $L^2(A_G G(F)\backslash G(\mathbb A_F))$ with right action $\pi$. For a closed subspace $S$, `HasTraceClassCompressions` requires $P_S\pi(f)|_S$ to be trace class for each smooth compactly supported adelic test $f$. The projection $P_S$ is orthogonal. The subspace need not be invariant.

Fix a spanning frame $X$ at infinity and a compact open level $U$ at the finite places. For a vector $y$, `FrameDisplacement` with bound $R$ requires
\[
   \|\pi(c_i(t))y-y\| \le R |t|\,\|y\|
\]
for every smooth one-parameter subgroup with initial tangent $X_i$. The parameter $R$ bounds displacement per unit time.

Under the compression hypothesis, `HasTraceClassCompressions.exists_finrankBound` gives $C\ge 0$ and a natural number $b$ such that
\[
   \dim W \le C R^b \qquad (R\ge 1)
\]
for every finite-dimensional $W\subset S$ fixed by $U$ whose vectors satisfy this displacement condition. Neither an eigenvector condition nor smoothness of the vectors in $W$ enters the bound.

The argument adapts the test estimate of `AdelicTraceCount`. Subadditivity of displacement under products of isometries bounds the displacement of a unit vector by $nRr$ on a frame box of radius $r$ in $n$ directions. Taking $r=\varepsilon/R$ for sufficiently small fixed $\varepsilon$ bounds the real part of each diagonal coefficient below by $1/2$. Lift the smooth archimedean tests to the finite level. On a level-fixed vector their integrated diagonal coefficients agree with the corresponding archimedean integrals. Orthogonal projection onto $S$ preserves these diagonal coefficients, so `HasSmoothFrameTests.polynomialBound` applies to an orthonormal basis of $W$.
