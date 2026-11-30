# Cyclic test factors on Weil restriction points

The distinguished local field chart and the ordered split matrix chart realize
test functions on the actual local points of the Weil restriction. The tests
are also expressed on the upper completions, as required for forming finite
tensors over the upper number field.

At the distinguished place, `exists_distinguishedUpperPlaceTest` identifies the
single upper place by `subsingleton_finitePlacesAbove_of_tensorField`.
`tensorUniqueCompletion` and the supplied field comparison identify its
completion with the prescribed local field. Evaluation of the pullback at
the upper adelic coordinate uses `finiteComponent_cyclicWeilAdelicMap`.
`exists_distinguishedLocalOrbitalNeighborhood` pulls back the open elliptic
nonvanishing neighborhood through `weilFinitePlaceGroupEquiv`. The chart
intertwines the two twists by `localPointsEquiv_twist`, so
`localTwistedOrbitalNonvanishingAt_of_equiv` transfers the orbital measures
and the nonzero value.

At a split place, `weilSplitFinitePlaceGLCoordinates` composes the local
Weil comparison with ordered matrix coordinates. The action rotates those
coordinates. `exists_splitWeilCuspidalTest` uses
`exists_splitCuspidalEllipticTest` and expresses its test as a product of
normalized subgroup indicators and the last cuspidal factor.
`exists_splitUpperPlaceTests` reindexes and transports the factors to the
upper completions, preserving vanishing constant terms for the last factor.

These comparisons implement the prescribed local factor and the split
cuspidal factor in the global argument of Arthur–Clozel (1989), Chapter 1,
proof of Proposition 2.7, printed pp. 15–16.
