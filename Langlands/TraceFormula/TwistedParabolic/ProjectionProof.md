# Orbit coordinates on the fixed relative space

`Langlands.TraceFormula.TwistedParabolic.projection` proves
[`ProjectionStatement`](ProjectionStatement.md) for an arbitrary based action
and arbitrary relative reflection data. The proof uses the [fixed spaces](Character.md),
the [orbit means](Cutoff.md) and the [ordinary projections and weights](../../GroupScheme/Rational/ArthurRelativeCombinatorics.md).
The lemmas below are in `ProjectionProof`.

Write $f$ for the action on real cocharacters, $\Delta$ for the simple roots,
$A_K$ for the common kernel of the roots in $K$, and $C_K$ for the span of their
coroots. Write $p_K$ for the projection onto $A_K$ along $C_K$.

## Stable levels

`relativeRootReflectionExistence` supplies reflection data. For any choice,
uniqueness of the coroots from `relativeRealCoroot` lets
`FixedSubtorusReflection.coroot_transport` identify $f(\alpha^\vee)$ with
$(\sigma\alpha)^\vee$, where $\sigma$ is inverse pullback on simple roots.
The real pairing is invariant under the two actions. Thus $C_K$ and $A_K$ are
stable whenever $K$ is stable. At the identity automorphism, cancellation of
the torus inclusion in the based square shows that the torus map is the
identity, so the permutation is trivial and every vector is fixed.

For fixed $x$, the difference $f(p_K x)-p_K x$ belongs to both $A_K$ and $C_K$.
Their disjointness gives `fixed_level`. If $J\subseteq K$ and $x\in A_J$ is
fixed, then $p_K x$ and $x-p_K x$ are fixed and lie in $A_K$ and $A_J\cap C_K$
respectively. This proves the direct sum in `fixed_sum`, using the ordinary
disjointness theorem for these summands.

## Orbit means

Let $J$ be the union of the orbits in $I$ and $L$ the tuple of means outside $I$.
By `ArthurRelative.weight_coroot`, a simple coroot contributes $1/|o|$ to the
coordinate of its own orbit $o$ if retained, and zero to every other coordinate.
Each orbit is nonempty, so `project_surjective` lifts a tuple by choosing one
coroot per retained orbit and multiplying each coefficient by its orbit size.
The formula also shows that $L$ kills $C_J$. All full weights vanish on $A_\Delta$.
On the complementary space $C_\Delta$, the formula on simple coroots gives
$Lf=L$ by span induction. Stability of $A_\Delta$ extends this equality to the
whole space.

On $C_\Delta$, `weight_perm` proves equivariance of the full weights by checking
it on the same generators. For a fixed vector, iteration around a cycle shows
that each weight equals the mean on its orbit (`weight_fixed`). In particular,
if $x$ is fixed in $U=A_J\cap C_\Delta$ and $Lx=0$, its full weight coordinates
outside $J$ vanish. The simple coroot expansion `expansion` then places $x$ in
$C_J$. Since $x\in A_J$, this gives $x=0$.

## Kernel and comparisons

Set $N=C_J+A_\Delta$. For every $v$, `level_diff` puts $p_J v-p_\Delta v$
in $U$, with residual in $N$. On $U$ take $g=1-f$. Its image is killed by $L$,
so the preceding injectivity on fixed vectors gives
$\operatorname{im}g\cap\ker g=0$. Rank-nullity now yields
$U=\operatorname{im}g\oplus\ker g$. Thus every $v$ differs from a fixed
$w\in U$ by an element of $N+\operatorname{im}(1-f)$, with the last image
taken on the whole space. Invariance of $L$ and vanishing on $N$ imply $Lw=Lv$.
Uniqueness of $w$ gives both the kernel formula and, using surjectivity of $L$,
the bijection on the fixed relative space. This argument in `fixed_decomposition`
requires no finite-order assumption on the center. The bijection gives the
dimension by `finrank_relative`.

For each root outside $J$, its weight on $w$ is the corresponding orbit mean
on $v$. Testing strict positivity on orbits is therefore equivalent to testing
all those roots, which gives `strict_eq` by `ArthurRelative.tauHat_eq`. If $v$
is fixed, both level projections are fixed. Their difference has the required
coordinates by `level_diff`, so uniqueness gives `ordinary`.
