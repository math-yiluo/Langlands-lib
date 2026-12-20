# The radical average and quotient descent for split GL₂

`GLTwo.DescentStatement` applies `CentralAverageStatement`,
`ParabolicDescentStatement`, `DiagonalDescentStatement` and
`GLTwo.CutoffStatement` as hypotheses. Work in $A=\mathrm{GL}_2(\mathbb A_\mathbb Q)$
with $\Gamma=\mathrm{GL}_2(\mathbb Q)$, rational upper triangular group
$B$, upper unitriangular adelic group $N$ and its rational subgroup $\Lambda$.
Write $H=\mathfrak A_G\Gamma$ and use the full central average $f^1$.

The normalized radical quotient measure $dq$ has mass one. For every
continuous compactly supported $f$, the group and Borel kernels are jointly
continuous. At $x,y\in A$ the sum over $\Gamma$ of $f^1(x^{-1}g y)$ has
sum `groupKernel f x y`. The integrable function $S(x,y,\cdot)$ on
$\Lambda\backslash N$ satisfies

$$
 S(x,y,[n])=\sum_{p\in B} f^1(x^{-1}p n y),\qquad
 K_B(x,y)=\int_{\Lambda\backslash N}S(x,y,q)\,dq .
$$

The first equality is a `HasSum` for every $n$, so one can choose
representatives adapted to the level of the test. For every real $t$,
the series of cutoff Borel diagonals has the same sum with any section
of $B\backslash\Gamma$. The difference of the group diagonal and this sum
is measurable, bounded on compact subsets of $A$, invariant under $H$,
and agrees at $x$ with the measurable `quotientDiagonal` at $[x]$.
This local assertion leaves integrability over $H\backslash A$ open.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9217–9220, 9443–9456 and 9513–9519. This specializes the two
standard parabolics and the identity twist with trivial character. The
local assertions use just compact support and continuity. The single
simple root gives the strict cutoff at $t=\alpha(T)$ as in `GLTwo`.
