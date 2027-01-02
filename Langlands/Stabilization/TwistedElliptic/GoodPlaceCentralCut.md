# A common auxiliary level excluding the rational centre

For a semisimple group $A$ over a number field $F$, an
`IsNormalizedRadicalTest` is a continuous compactly supported complex
function $f$ on $A(\mathbb A_F)$ satisfying the adelic test conditions
of `IsAdelicTestFunction`, with $f(1)=1$ and

$$\int_{N_P(\mathbb A_F)} f(xny)\,dn=0$$

for every proper rational parabolic $P$ and all adelic $x,y$. The measure
is `properParabolicHaarMeasure` for the specified radical.

`HasCentralCut` for a subset $V$ at a finite place $v$ requires that
$g(x)=f(x)1_V(x_v)$ is again such a test. It also requires $g(x)=0$ whenever
$x_v=q_v$ for a nonidentity rational point $q$ of the scheme-theoretic
centre. This excludes the whole slice through $q_v$, so changing a
different coordinate leaves this vanishing intact.

`GoodPlaceCentralCutStatement` takes two such tests, on semisimple groups
$A$ and $B$ with affine, locally finite type models over $F$. Outside a
finite set of finite places it works for every topological group
isomorphism $i:A(F_v)\to B(F_v)$. Every neighbourhood of one in $A(F_v)$
contains a compact open subgroup $K$ such that **each** open subgroup
$J\le K$ gives `HasCentralCut` on both sides, using $J$ and $i(J)$
respectively.

This is an internal step in comparing nonidentity terms in
`GoodPlaceKernelMatchingStatement`. At a place where the fixed tests
factor off subgroup indicators, shrinking those subgroups can remove the
nontrivial rational centre, which is finite. The use of the same level on
both groups allows the same local restriction on a pair of tests.
Existence of the initial tests and equality of the remaining noncentral
contributions are separate questions.
