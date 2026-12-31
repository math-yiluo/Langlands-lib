# A quasi-semisimple identity admitting no special prenorm

`specialPrenormCounterexample` proves `SpecialPrenormCounterexampleStatement`.
Use `specialPrenormRealization` for a connected reductive real group, twist,
quasi-split chart and twisted inner form with the degree-four unitary data.
The identity is rational and quasi-semisimple, so `prenormExistence` gives
an ordinary prenorm for this same inner form.

The second part of `specialPrenormObstruction` applies to the realized
Galois involution, its action on the matrix coordinates, the cochain value
and the full fixed subgroup. It rules out a special prenorm at **every**
geometric point of the chart. In particular the existence clause of
`SpecialPrenormConclusion` is impossible, even before asking that the
stable centralizer have quasi-split identity component. This contradicts
`SpecialPrenormStatement` in universe zero.

Finally `QuasiSplitSpecialPairStatement` in that universe would imply
`SpecialPrenormStatement` by `specialPrenormReduction` with `specialCentre`,
`prenormExistence` and `specialInner`. Contraposition gives the second
negation. These conclusions concern the formal universal assertions of
III.4.9 and III.4.8. They leave the comparison of existing special prenorms
and the regular case intact.
