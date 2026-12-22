# Proof of `FinitePlaceDensityStatement`

The module `Langlands.TraceFormula.Ordinary.FinitePlaceDensityProof` proves
`Langlands.TraceFormula.Ordinary.FinitePlaceDensityStatement` of
`Langlands.TraceFormula.Ordinary.FinitePlace` in every universe `u`, as the
theorem `Langlands.TraceFormula.Ordinary.finitePlaceDensity`.

For a Hausdorff, locally compact, totally disconnected topological group $G$,
a closed normal subgroup $Z$ contained in the centre, a smooth unitary
character $\zeta$ of $Z$ and weights $W$ on $G/Z$ (`FiniteWeights (G ⧸ Z)`),
the statement has two clauses.

1. Every $f\in\mathcal H(G,\zeta)$ (`Hecke.CentralCharacterTest Z ζ`) is
   bi-invariant under a compact open subgroup $K$ of $G$ contained in any
   prescribed open subgroup $U$. This is
   `FinitePlaceInclusion.exists_isBiInvariant_le`: it takes the compact open
   subgroup of `CentralCharacterTest.exists_isBiInvariant` and, by van
   Dantzig's theorem, a compact open subgroup inside its intersection with
   $U$.
2. `(finiteHecke Z ζ).DenseInclusion (finiteSchwartz Z ζ W)`: the identity on
   functions is a continuous injective linear map with dense range. This is
   `FinitePlaceInclusion.finiteHecke_denseInclusion`, which transports
   `NonarchimedeanHecke.denseRange_toCentralSchwartz` (the central-character
   form of Waldspurger, *La formule de Plancherel pour les groupes
   p-adiques*, III.6, p. 271) to the `TestModel` spaces, using the weights
   $\Xi\circ q$ and $\sigma\circ q$ pulled back along $q : G\to G/Z$, a
   compact open subgroup of $G$ inside the inverse image of `W.level`, and
   compact lifts of the sublevel sets of $\sigma$.

The Lean proof introduces the group, its instances, $Z$, the centrality
hypothesis, $\zeta$ and $W$, and combines the two results. The closedness of
$Z$, a hypothesis of the statement, is not used.
