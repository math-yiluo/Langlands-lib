# Translation in the fibres of the local projections

Arthur, *A stable trace formula I. General expansions*, §9, pp. 116–117,
passes from (9.2) to the orbit contributions (9.4). `LiftOrbitsStatement`
isolates the group action and its counting measure.

Use `B` for the ordinary dual groups in common torus coordinates and `A`
for their preimages on the simply connected cover of the derived group.
`LeviCover` records the properties of the covering map used here. Its
pullback on characters carries the full set of ambient coroots onto the
coroots on the cover, and takes the integral equations of each intermediate
fixed centre into those of its preimage. On torus points the map commutes
with the ambient based actions. The equations refer to
`DualTorusPlacement.fixedEquations`, including both the coroot lattice and
the differences under the based action.

For a chosen $s=s'_R$, `B.params s` models
$s Z(\widehat R)^\Gamma/Z(\widehat G)^\Gamma$ by `LiftCoset`. The $i$th
projection restricts both Levi actions to the given subgroup $H_i$
(in the application the local Galois image), and passes to the quotient by
$Z(\widehat L_i)^{H_i}$. Its target has translating group
$Z(\widehat R)^{H_i}$. This keeps the marking, with one parameter per coset.

Under `B.Splits`, the ordinary quotient
$\bigcap_i Z(\widehat L_i)^\Gamma/Z(\widehat G)^\Gamma$ is finite.
The quotient (9.3) injects into it via the covering map. Translation by
the ordinary quotient is free and preserves every projection. Thus each
orbit under (9.3) lies over one tuple of projected parameters. Several
orbits may lie over the same tuple.

`OrbitSum` uses any finite set $S$ of global parameters. It gives
representatives in $S$ whose translates under (9.3) cover $S$ without
repetition. For any complex function zero off $S$, summation over $S$
equals the iterated sum over these representatives and all elements of
(9.3). The translates are taken in the full coset, so the counting argument
does not require $S$ to be invariant or the full coset to be finite.
