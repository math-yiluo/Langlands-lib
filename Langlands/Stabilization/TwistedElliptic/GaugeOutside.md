# Exactness on the complement of finitely many places

`small` uses compactness to bound adelic points trivial on a growing set
of places. Given a compact set $C$ and an identity neighborhood $D$, cover
$C\setminus\operatorname{int}D$ by the open sets where a single projection
differs from the identity. These sets cover by `ext_atPlace`. A finite
subcover shows that points in $C$ trivial at the chosen places lie in $D$.

For the three compact rectangles $L,M,N$ on $K,B,H$, the quotient map $π$
is open on adelic points by
`AdelicGroupPoints.isOpenMap_of_smooth_surjective_geometricallyConnected`.
The hypotheses follow from the fppf quotient and smooth connected kernel.
Thus $π(M)$ is a neighborhood of the identity as well as compact. For
large finite $s$, `small` gives equality of the restrictions of $π(M)$ and
$N$ to the subgroups trivial on $s$. To lift such a point, start with any
lift in $M$ and reset its coordinates on $s$ to the identity. The projection
`part` doing this preserves membership in $M$ by rectangularity and commutes
with homomorphisms.

For a lift $y$ obtained this way and $t$ trivial on $s$, one has
$i(t)y\in M$ exactly when $t\in L$. Indeed apply `small` to the compact
$i(L)M$ with neighborhood $M$, and to $i^{-1}(MM^{-1})$ with neighborhood
$L$. The latter set is compact since $i$ gives a closed embedding. This
proves `outside_fibres` without a choice of integral models for the three
rectangles.

`patch` replaces the coordinates on $s$ by arbitrary local test sets and
retains the condition on `part`. It is measurable for open local sets by
continuity and compactness of the original rectangle. `patch_fibres`
combines `outside_fibres` with the [one-place fibre condition](GaugeFibre.md)
using `finiteSetDecomposition` to assemble the lifts.
