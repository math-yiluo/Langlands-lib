# Restriction along a local homeomorphism is ordinary inverse image

Let \(f : S \to T\) be a continuous map, \(R\) a commutative ring, and
`opensSheafEquiv X` the equivalence between sheaves on the opens of \(X\)
and sheaves on the local-homeomorphism site of \(X\).

`opensPullbackIso f` is the natural isomorphism, for open sets \(U\) of
\(T\), between the open inclusion \(f^{-1}(U) \to S\) and the base change
of the open inclusion \(U \to T\) along \(f\) (`pullbackSiteMap f`). The
concrete pullback consists of pairs \((u, s)\) with \(u = f(s)\), so the
first coordinate is determined by \(s\) and the pullback is homeomorphic
to \(f^{-1}(U)\) over \(S\).

`sitePushforwardIsoOrdinary f R` identifies `sitePushforward f R`, the
direct image on local-homeomorphism sites by precomposition with base
change, with the ordinary direct image of sheaves of \(R\)-modules
`TopCat.Sheaf.pushforward (ModuleCat R) f`, through the two opens
equivalences. On an open \(U\) of \(T\), both evaluate a sheaf on \(S\) at
\(f^{-1}(U)\), compatibly with restriction by naturality of
`opensPullbackIso f`.

Now let \(f\) be a local homeomorphism. `pushforwardIsoOrdinary f hf R`
identifies the direct image `pushforward f hf R` of
`Langlands.Topology.LocalHomeomorphRestriction`, computed by base change
of local homeomorphisms, with the ordinary direct image.
`restrictionIsoOrdinary f hf R` identifies the restriction functor
`restriction f hf R` of that module, induced by composition with \(f\),
with the ordinary inverse image `TopCat.Sheaf.pullback (ModuleCat R) f`.
It follows from `restrictionPushforwardAdjunction` and the ordinary
inverse image–direct image adjunction by uniqueness of left adjoints.
