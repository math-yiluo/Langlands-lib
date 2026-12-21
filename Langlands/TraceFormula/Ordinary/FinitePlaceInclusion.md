# The inclusion of the finite-place Hecke tests into the Schwartz tests

The module `Langlands.TraceFormula.Ordinary.FinitePlaceInclusion` compares two
formalizations of Arthur's spaces at a nonarchimedean place: the `TestModel`
spaces `finiteHecke Z ζ` and `finiteSchwartz Z ζ W` of
`Langlands.TraceFormula.Ordinary.FinitePlace`, and the spaces
`NonarchimedeanHecke Z ζ` and `CentralSchwartz Ξ σ Z ζ` of
`Langlands.TraceFormula.Ordinary.Nonarchimedean` and
`Langlands.TraceFormula.Ordinary.CentralTest`. It transfers the inclusion and
density of `Nonarchimedean` to the `TestModel` spaces.

The spaces are Arthur's $\mathcal H(G,\zeta)\subset\mathcal C(G,\zeta)$ of
*A stable trace formula I*, §1, pp. 13–14. The density is the central-character
form of Waldspurger, *La formule de Plancherel pour les groupes p-adiques*,
III.6, p. 271, where $C_c^\infty(G)$ is contained and dense in $C(G)$.

## Setting

$G$ is a Hausdorff, locally compact, totally disconnected topological group,
$Z$ a normal subgroup contained in the centre, $\zeta$ a smooth unitary
character of $Z$ (`Hecke.SmoothUnitaryCharacter Z`), and $W$ weights on
$Q=G/Z$ (`FiniteWeights (G ⧸ Z)`): a continuous positive $\Xi$, a continuous
nonnegative $\sigma$ with compact sublevel sets $\{\sigma\le R\}$, and an
open subgroup `W.level` of $Q$ under which $\sigma$ is bi-invariant. The
pullbacks along $q : G\to Q$ are `pullXi Z W` $=\Xi\circ q$ and
`pullHeight Z W` $=\sigma\circ q$.

## Contents

The section `Weights` checks that the pulled-back weights satisfy the
hypotheses of `Nonarchimedean`:

- `continuous_pullXi`, `continuous_pullHeight`, `pullXi_pos` and
  `pullHeight_nonneg`;
- `mk_center_mul`: $q(zg)=q(g)$ for $z\in Z$, which gives `pullXi_center_mul`
  and `pullHeight_center_mul`;
- `exists_compact_sublevel`: for every $N$ there is a compact $C\subseteq G$
  with $\{g : \sigma(q(g))\le N\}\subseteq ZC$. This lifts the compact set
  $\{\sigma\le N\}$ of $Q$ by
  `CentralCharacterTestSupport.exists_isCompact_image_superset` and uses
  `CentralCharacterTestSupport.mem_mul_of_mk_mem_image`;
- `exists_level` (in the next section): a compact open subgroup $K_0$ of $G$
  inside $q^{-1}(\texttt{W.level})$, so that $\sigma\circ q$ is
  $K_0$-bi-invariant.

The same section has `ofCentralSchwartz W`, the identity on functions as a
linear map from `CentralSchwartz (pullXi Z W) (pullHeight Z W) Z ζ` to
`(finiteSchwartz Z ζ W).Tests`. Both spaces consist of the
$\zeta^{-1}$-equivariant functions in `schwartzSubmodule` for the
pulled-back weights (`centralSchwartz_mem`), so the map is surjective
(`surjective_ofCentralSchwartz`). It is continuous
(`continuous_ofCentralSchwartz`): by the universal property
`CentralSchwartz.continuous_iff_continuous_comp` it is enough to treat each
level $C_K(G,\zeta)$. There the map factors through `finiteLevel Z ζ W K`,
whose topology is the subspace topology of the same Harish-Chandra level as
the topology of `CentralSchwartz.Level`, followed by the continuous
`finiteLevelInclusion`.

The remaining results:

- `exists_compactOpenSubgroup_le`: every open subgroup contains a compact
  open subgroup (van Dantzig), from
  `HarishChandraSchwartz.exists_isBiInvariant_schwartzBruhat`.
- `exists_isBiInvariant_le`: each $f\in\mathcal H(G,\zeta)$ is bi-invariant
  under a compact open subgroup inside any prescribed open subgroup $U$. Take
  the compact open subgroup $K_1$ of
  `CentralCharacterTest.exists_isBiInvariant` and a compact open subgroup of
  $K_1\cap U$.
- `mem_finiteSchwartz`, `toFiniteSchwartzLinear` and `toFiniteSchwartz W hZ`:
  the identity on functions from `finiteHecke Z ζ` to `finiteSchwartz Z ζ W`.
  Membership comes from `NonarchimedeanHecke.toCentralSchwartz` and
  `centralSchwartz_mem`. The map is continuous because `finiteHecke Z ζ` has
  the discrete starting topology, so `TestModel.continuous_iff` reduces
  continuity to `⊥ ≤ _`. `toFiniteSchwartz_apply` states that it preserves
  values.
- `injective_toFiniteSchwartz`: injectivity, since the map preserves values.
- `denseRange_toFiniteSchwartz`: dense range. The composite
  `ofCentralSchwartz W ∘ NonarchimedeanHecke.toCentralSchwartz` has dense
  range by `DenseRange.comp`: the first map is continuous and surjective, and
  the second has dense range by `NonarchimedeanHecke.denseRange_toCentralSchwartz`
  with $K_0$ from `exists_level` and the compact sublevels from
  `exists_compact_sublevel`. Its range lies in the range of
  `toFiniteSchwartz W hZ`, since both maps preserve values.
- `finiteHecke_denseInclusion`: `(finiteHecke Z ζ).DenseInclusion
  (finiteSchwartz Z ζ W)`, which packages the last four items.

With `exists_isBiInvariant_le`, `finiteHecke_denseInclusion` gives both
clauses of `FinitePlaceDensityStatement` for each group, central subgroup,
character and weights. The closedness of $Z$, a hypothesis of that statement,
is not used.
