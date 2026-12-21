# Finite-place tests on the rational components

The component construction of `Ordinary.ComponentModels` applies to every
`MultipleGroup F`, in particular to `K.toMultipleGroup` for a local
`KFamily F`. We now specialize `Ordinary.FinitePlace` on those same point
groups. The central torus and character convention comes from Arthur,
*A stable trace formula I*, §1, pp. 13–14 of the retained PDF. The
fixed-level seminorms follow Waldspurger, *La formule de Plancherel pour
les groupes p-adiques*, III.6, p. 271, using the weights on the quotient.

## Point groups and the common character

Use `RationalTest.componentTopology` and `torusTopology` as local instances.
Both are the canonical `rationalPointTopology`. Reductivity gives an affine
scheme locally of finite type by affineness of the structure map and
smoothness. The torus is affine by its closed immersion into any one of
the components. In particular the choice of a component supplies only
a proof of affineness.

Over a Hausdorff topological field the map on torus points is a closed
embedding by `isClosedEmbedding_rationalPointMap`. Its inverse on the
image is continuous, so each character on an image obtained from a
continuous common character is continuous. The component groups are
locally compact over a locally compact field and totally disconnected
at finite places. Their closed central subgroups inherit these properties.
For such a subgroup, van Dantzig gives the open subgroup basis. Apply
`isLocallyConstant_of_continuous_complex_character` after the inclusion
of the circle into the complex units. This proves local constancy in the
circle itself and supplies `smoothCharacter` from continuity alone.

## Test spaces

`heckeFinite` and `schwartzFinite` are spaces of functions on the tagged
union. Each uses the finite product of the corresponding locally convex
test topologies. `heckeFiniteRestrict` returns a `Hecke.CentralCharacterTest`.
Its support projects to a compact set and the function is locally constant
on its component (`heckeFinite_regular`). Both spaces satisfy the common
inverse-character law with the actual maps on rational points.

`schwartzFinite` takes quotient weights for each component. For the
Harish-Chandra choice use `FiniteWeights.ofIwasawa` with the parabolic
modulus and the closed linear realization of the quotient. The integral
uses the square root of this modulus. The construction does
not infer an Iwasawa decomposition from the group scheme.

Given `FinitePlaceDensityStatement`, `heckeFinite_level_of` yields a
compact open level within any specified open subgroup on the component.
With the same hypothesis, `heckeFinite_dense_of` applies the continuous
dense inclusion componentwise and uses the topological product theorem
of `ComponentModels`. All of its group topology, centrality, closedness
and character hypotheses are discharged here.
