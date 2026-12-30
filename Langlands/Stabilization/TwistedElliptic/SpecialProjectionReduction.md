# Common projections from maps of central enlargements

The construction of `Enlargement.CommonProjection` in
`SpecialMeasureReduction` needs both an algebraic comparison and a
normalization of measures. This module separates the two by introducing a
third enlargement and comparing it to each of the given ones. This is an
internal reduction of `SpecialEnlargementProjectionStatement`.

## The group maps

An `Enlargement.CentralMap` fixes the original group and sends the auxiliary
central torus to the auxiliary central torus by a surjection with geometrically
connected fibers. It carries any original group part of a geometric adelic
point to a part of its image. Indeed, a factorization of the difference
through the source torus gives the required factorization through the
target torus on the same test scheme.

An `Enlargement.InnerProjection` also includes a smooth surjective map of
inner models with geometrically connected fibers, presented as an fppf
quotient by a closed central torus. The same torus presents the central
map as a quotient, with image in the enlarged rational stabilizer. The
two torus inclusions agree over the algebraic closure via the source
inner isomorphism. The projection commutes with the inner isomorphisms
over the algebraic closure. The structure also records the corresponding
equality on adelic points extended to the geometric adeles. Its adelic map is
continuous by `AdelicGroupPoints.map` and open by
`Global.isOpenMap_adelic_postcomp`. For representatives of related points,
`Related.stabilizes` applied to the aligned images of each multiplier gives
the full inverse image of the target stabilizer. This constructs the
`OpenProjection` used in the integration formulas.

## Inputs and combination

`SpecialCommonEnlargementStatement` asks for a third enlargement of the
first model and resolution, with an inner model admitting such projections
to both given inner models. `SpecialProjectionKernelStatement` asks that
each individual projection, at related representatives, admit one kernel
measure for the two Weil formulas in `OpenProjection.SameKernel` when the
ambient measures are connected Tamagawa measures and the stabilizer
measures satisfy `Inner.IsTransport`. Both are hypotheses of the reduction.

`specialEnlargementProjection_of_kernel` takes those two inputs together
with `ConnectedTamagawaStatement` and `SpecialTransportStatement`.
`Related.exists_equiv` supplies the graph and endpoint conditions. Choose
a point of the third space related to the first by the identity conjugator.
The test defining `Related` then gives the relation to the second point by
the specified conjugator, as expressed by `Related.change_source`. Choose
one representative upstairs, a connected Tamagawa measure on its ambient
group and a transported measure on its stabilizer. The latter is Haar and
right invariant by its defining conditions. The individual formulas apply
twice to these same measures.

Finally, each element of the common adelic group translates the upstairs
representative to an admissible one by `admissible_acts`. The descent
assertion in `specialSpaceStatement` gives a point with that representative.
`Related.translate` compares it to each of the translated points downstairs.
Removing the identity conjugator again proves the required intertwining
by the graph property. The argument uses no measure comparison between
special spaces.
