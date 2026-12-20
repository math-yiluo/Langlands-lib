# Variation of the central average along the radical

`GLTwo.OscillationStatement` assumes `CentralAverageStatement`. Take a
test $\varphi$ in `CompactSmoothAdelicGLTest ℚ 2`, the span of products
of smooth compactly supported archimedean tests and compactly supported
locally constant finite tests. Let $f$ be its pullback to the adelic points
of the group scheme and use the positive-centre average $f^1$ of `GLTwo`.
The statement includes continuity and compact support of the pullback.

For every compact $C$ of outer factors it asserts the existence of a
compact $R$ in the upper unitriangular group $N(\mathbb A)$ meeting each
coset modulo $N(\mathbb Q)$, a compact $D\supset C$ and a constant $L\ge0$.
If $u\ge0$ and $y=b\,a(u)k$ belongs to `InSiegel C u` then for all
$n\in R$, the point $ny$ belongs to `InSiegel D u` and

$$
\left|f^1(g\,y^{-1}ny)-f^1(g)\right|\le L e^{-u}
\qquad(g\in \mathrm{GL}_2(\mathbb A_\mathbb Q)).
$$

This specifies a common set of representatives for all the stated $u,y$.
There is no requirement that the choice of one representative in each
coset be measurable.

## Origin of the estimate

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 8491–8495, 8617–8624, 9443–9456 and 9628–9645 give the test,
central average and the radical averages in the signed sum. The estimate
is a direct rank-one approach to cancellation. The general argument at
lines 9748–9757 introduces a Fourier transform on the Lie algebra.

Indeed $y^{-1}ny=k^{-1}a(u)^{-1}(b^{-1}nb)a(u)k$. At the finite places
one can choose $n$ in a sufficiently small neighbourhood of the identity
so the resulting translation fixes the finite tests for every relevant
$b,k$. The additive rational diagonal is dense in the finite adeles.
Together with compactness of the radical quotient this permits compact
representatives with the specified finite restriction. At infinity,
conjugating the upper unitriangular matrix $b^{-1}nb$ by $a(u)^{-1}$
multiplies its upper right entry by $e^{-u}$. Smoothness gives the
first-order estimate on compact sets. The multipliers stay in a compact
set, so a nonzero difference confines $g$ modulo the centre to a fixed
compact set by the support of $f$. The common compact bound for the
central integrals then gives the same order of variation for $f^1$.
