# Adelic levels on the split torus

`levels` supplies the `AdelicLevels` for the one-dimensional torus of
`OutsideSplitSpectrum`. This identifies its local integral-unit subgroups
with the compact open level on the outside adelic group used for unramified
labels in Arthur, *A stable trace formula I*, §3.

The equivalence `adelicCoordinate` evaluates the unique split coordinate on
points over the full adele ring. The split-torus point topology gives
continuity in both directions. Naturality under the algebra projections
identifies this coordinate with the finite idèle components and the
infinite component. Hence an adelic point belongs locally to `level v`
exactly when its idèle has valuation exponent zero at \(v\), written
multiplicatively as \(1\). The finite set `nonunitPlaces` contains every
exception.

The infinite and finite equalities also restrict the equivalence to
`awayCoordinate`, between points trivial at infinity and in \(V\) and
the corresponding subgroup `SplitTorus.Away`. Pulling back the compact
open subgroup `SplitTorus.awayCompact` of `SplitTorusProduct` gives
`awayLevel`. The valuation criterion identifies its image in the full
adelic group with `CanonicalSelectedTrace.outside`. Thus the level system
uses the prescribed local groups for every finite set \(V\).
