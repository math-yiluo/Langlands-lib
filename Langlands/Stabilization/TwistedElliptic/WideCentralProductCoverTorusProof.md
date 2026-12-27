# Geometric adelic factorization for a central product

`wideCentralProductCoverTorus` applies the reduction
`wideCentralProductCoverTorus_of_wideCoverTorus` to `wideCoverTorus`.
The reduction factors the given torus through the connected subgroup and
uses its maximality there. The local central product description gives a
derived cover of that subgroup from the cover of the open subgroup of the
factor, by `CentralFactor.derivedCover`.

Choose a point of the connected subgroup mapping to the given ambient
point. The geometric adelic factorization `wideCoverTorus` applies to
this lift. Mapping the two factors back into the ambient group gives
the required equality there.
