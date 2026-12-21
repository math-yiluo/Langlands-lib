# Inclusion of rational twisted parabolic subsets

`Langlands.TraceFormula.TwistedParabolic.rational` proves
[`RationalStatement`](RationalStatement.md). Let $G$ be connected reductive over a
number field $F$. Fix a maximal split torus $T$ and a generic cocharacter $\nu$
that selects the minimal parabolic $P_0$ and its Levi $M_0$. In the
[rational twisted space](Rational.md), the chosen point $\delta_0$ induces
an algebraic automorphism $\theta$ preserving both $P_0$ and $M_0$.
The classification concerns standard parabolics containing $P_0$.

## The normalizer in the left chart

Every rational point has a unique expression $g\delta_0$ with $g\in G(F)$.
`RationalSpace.adjoint_sections` applies `TwistedSpace.ad_left` and compatibility
at $\delta_0$ to identify the bitorsor adjoint on a section $x$ with
$g\theta(x)g^{-1}$. This is the evaluation of the algebraic adjoint by
`comp_innerIso_hom` and `constantPoint_rationalPoint`.

For a standard $P$, `RationalSpace.chart_mem_normalizer_iff` proves
$$
 g\delta_0\in N_X(P)\quad\Longleftrightarrow\quad
 g\in P(F)\ \text{and}\ \theta(P)=P.
$$
Indeed, normalization says $P=\theta^{-1}(\operatorname{Int}(g)^{-1}P)$
as subgroup functors on all test schemes. Since $P_0\subseteq P$ and
$\theta(P_0)=P_0$, pulling back along $\theta$ shows that
$P_0\subseteq\operatorname{Int}(g)^{-1}P$. Represent $P$ by a parabolic
subgroup via `parabolicDynamic`. The two inclusions now give $g\in P(F)$ by
[`mem_rationalPoints_of_minimalParabolic_le_comap`](../../GroupScheme/Rational/RankOneParabolicConjugacy.md),
which uses uniqueness of the standard conjugacy representative and parabolic
self-normalization. Conjugation by such a $g$ preserves $P$ on every test,
so the displayed condition follows in both directions. Taking $g=1$ gives
nonemptiness for stable $P$. The chart identifies the whole normalizer in
that case with $P(F)\delta_0$.

## From orbits to stable standard parabolics

Let $\Delta$ denote the simple relative roots. For each based action $b$,
[transport](BasedProof.md) carries $P_J$ to $P_{b(J)}$ for every $J\subseteq\Delta$.
The injectivity in `standardParabolicOrder` therefore makes stability of $P_J$
equivalent to $b(J)=J$. On $\Delta$ this is invariance of membership under
the permutation $\sigma$ of $b$.

`existsUnique_roots_iff` extends this invariance to all integer powers by
induction. Membership then descends to the orbit quotient, giving a set $I$
of orbits with union $J$. Conversely any such union is invariant. Every orbit
has a representative, so `roots_subset_roots_iff` shows that the union map
preserves and reflects inclusion. This also gives uniqueness of $I$.

`standardCocharacter` realizes each $P_J$ as a dynamic parabolic. The empty
index gives $P_0$ by `standardParabolicEndpoints`, and `standardParabolicOrder`
gives $P_0\subseteq P_J$. Conversely, `standardParabolicClassification`
provides an index for every dynamic parabolic containing $P_0$. Thus
$I\mapsto P_{\operatorname{roots}(\sigma,I)}$ is a surjective order embedding
onto the stable standard parabolics.

## Recovering inclusion from rational points

Suppose $P_J(F)\subseteq P_K(F)$. For $a\in J$, choose the rational
reflection representative $n_a$ of `relativeRootReflectionExistence`.
It centralizes the scheme-theoretic kernel of $a$, so
`representative_mem_standardLeviPoints` puts it in $M_J(F)\subseteq P_J(F)$.
It therefore belongs to $P_K(F)$. As it normalizes $T$,
`normalizerPoints_inf_standardParabolicPoints_le` puts it in $M_K(F)$.

For a standard cocharacter $\zeta$ of $K$, this implies that $n_a$ centralizes
$\zeta$. Hence its Weyl action preserves pairing with $\zeta$. The reflection
formula and $\langle a,a^\vee\rangle=2$ give
$$
 \langle a,\zeta\rangle=\langle s_a(a),\zeta\rangle
 =-\langle a,\zeta\rangle.
$$
The integral pairing is zero, whereas every simple root outside $K$ pairs
strictly positively. Thus $a\in K$. This proves `subset_of_standardParabolicPoints_le`,
and `standardParabolicOrder` gives $P_J\subseteq P_K$ on all tests.

For stable parabolics the chart criterion converts inclusion of normalizers
into inclusion of rational points. The preceding argument reflects this
inclusion, and the forward map preserves it by evaluation at the base.
Every nonempty standard normalizer comes from a stable parabolic by the same
criterion. The proof turns both surjective order embeddings into order
isomorphisms with `OrderIso.ofSurjective`, retaining the specified forward maps.
