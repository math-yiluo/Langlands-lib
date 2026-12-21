# Finite-place Hecke tests on rational components

The local spaces of Arthur, *A stable trace formula I*, §1, pp. 13–14,
use a single inverse central character on the components of a K-group.
The fixed-level Schwartz topology and the density of compactly supported
locally constant tests come from the nonarchimedean construction of
Waldspurger, *La formule de Plancherel pour les groupes p-adiques*,
III.6, p. 271. This module applies the central-character version in
`FinitePlaceInclusion` to the rational point models of `ComponentLocal`.

Let \(F\) be a characteristic-zero nonarchimedean local field, \(G\) a
multiple group over \(F\), \(Z\) its specified central torus and \(\zeta\)
a continuous circle-valued character of \(Z(F)\). For each component
choose `FiniteWeights` on its quotient by the image of \(Z(F)\).
`RationalTest.toSchwartzFinite` is a continuous complex-linear map from
`heckeFinite` to `schwartzFinite` for these weights. It preserves every
value on the tagged union, so it is injective and preserves the common
central character.

`TestModel.componentsMap` conjugates a product of continuous linear maps
by the two restriction equivalences. Its range is dense if each map has
dense range, by density in the product topology and surjectivity of the
equivalences. Applying this to `FinitePlaceInclusion.toFiniteSchwartz`
gives `RationalTest.denseRange_toSchwartzFinite`. The theorem
`RationalTest.heckeFinite_dense` combines these properties.

For each component and each prescribed open subgroup,
`RationalTest.heckeFinite_level` gives a compact open subgroup contained
in it under which the restriction of the Hecke test is bi-invariant.
The proof applies `exists_isBiInvariant_le` to that restriction. It uses
centrality of the torus image and requires no choice of Schwartz weights.
