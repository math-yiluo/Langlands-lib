# Normalized intertwining families on completed compact pictures

Let $G$ be connected reductive over a nonarchimedean local field, and take the
cocharacter centralizer, split component and compact models of `GalleryModels`.
Assume the common compact subgroup satisfies `GalleryCompact`. A
`GalleryModels.NormalizedPair` consists of the forward and reverse continued
pairs, a weight with the rational inverse composition formula `WeightFormula`,
and a real multiplier $c$ with $c^2$ equal to the weight, giving normalized
unitaries $U$ as in `RealNormalization`. The same multiplier applies in both
directions on the respective regular sets. `extendUnitary` extends a linear
isometry equivalence by density to an equivalence of the Hilbert completions.

`GalleryFamilyStatement` asserts existence of normalized pairs for every two
vertices. Given a `GalleryArrangement` with vertices $J$ and parameter map $L$,
fix a base chamber $P$ and choose any normalized pairs from $JP$ to $JS$ for
all indices $S$. The completed family $N_S(p)$ extends $U_S(Lp)$, and its
inverse extends the inverse on the dense picture. In either direction the
value on each vector of the dense picture is real analytic in $p$.

For adjacent chambers $Q,S$ with normal $v$, the transition
$N_Q(p)N_S(p)^{-1}$ is unchanged when $p$ is replaced by $q$ with $p(v)=q(v)$.
This is `TraceChambers.RankOneTransitions`. Moreover
$c_Q(Lp)c_S(Lq)=c_Q(Lq)c_S(Lp)$, and likewise for the weights. These identities
include the zeros of the multipliers.

This combines `GalleryOperatorsStatement` and `GalleryTransitionStatement`
with the parameter comparison of `GalleryArrangement`. It supplies the
unitaries and adjacent transitions for the weighted trace construction in
`TraceChambers`. The assertion of analyticity concerns vectors of the dense
compact pictures.
