# Rational frames for special enlargements

`specialRationalFrame` proves `SpecialRationalFrameStatement` from
`SpecialMeasureReduction`. This is the geometric comparison needed before
comparing measures. The construction uses the special translated cochain and
makes no measure comparison. The separate special-point hypothesis also
follows from the existence of the special pair in the translated-cochain
hypothesis.

## Keeping the ambient group fixed

Write \(P\) for the given enlargement, \(L\) for the quasi-split group,
\(\psi\) for the geometric inner isomorphism from \(G\) to \(L\), and
\(j_P,z_P\) for the two inclusions in \(P.H\). Take an inner model \(B\)
with geometric isomorphism \(e\) from `enlargementInner`. The maps
\[
 e^{-1} j_P\psi,\qquad e^{-1}z_P
\]
are equivariant on geometric points. For the first map the two descent
conjugations agree, and for the second the image in \(P.H\) is central.
`descends_of_geom_equivariant` gives maps \(j,z\) over the ground field.
Closed immersion and centrality descend along the field extension.

The inverse image of \(z\) along \(j\) is the twisted centre. Indeed,
\(\psi\) preserves the centre on geometric points by the commutation
criterion of `InnerFormCochain`. On the centre the inner conjugation in
the compatibility of the twists has no effect. The assertion on points
therefore follows from `P.overlap`. Both closed subgroups are smooth by
Cartier's theorem in characteristic zero, so
`range_le_of_algebraicClosurePoints` gives the two inclusions on all tests.

Multiplication \(G\times P.Z\to B\) is surjective on geometric points by
lifting through the product presentation of \(P.H\). The image factorization
`HomImage.exists_image` gives an fppf map onto a closed subgroup. This subgroup
contains every geometric point of the smooth target, so its inclusion is an
isomorphism. As in `AdelicPair.kernel_fst` in `KappaPairingProof`, the kernel
is the pullback of \(j\) along \(z\) followed by inversion. Its two projections
are closed embeddings, the first with image the twisted centre. The kernel is
recovered by pairing these projections. This supplies a `CentralTorusQuotient`
with ambient group \(B\) and the original descended embeddings.

Choose a resolution by `torusResolution`. `fromQuotient` uses the construction
of `AdelicPair.nonempty_of_generation` with this particular quotient. The
ordinary subgroup is the image of the product of the central torus and the
identity component of the stable centralizer. Reductivity of the component
comes from the cover in the resolution. Generation by this component and the
twisted centre supplies the restriction identity. The torus images and
quotient map are those of `CentralEnlargement`. Keeping the embeddings in
this construction gives the rational frame \(W\) together with the square
\(e j=j_P\psi\) and the inclusion of the transported central torus in \(z_P\).

## Identifying the stabilizers

Put \(E=\operatorname{Int}(j_P(w))e\). Factor a geometric point of the
ordinary enlargement as \(z(a)j(b)\). The central factor belongs to the
ordinary enlarged subgroup and its image under \(E\) belongs to the special
enlarged subgroup. Cancelling those factors reduces membership equivalence
to the two restriction identities and
`SpecialPrenormInner.mem_geomStable_iff_mem_I` for \(w\psi(b)w^{-1}\).
Smoothness gives reduced sources over the algebraic closure. The criterion
`SubgroupFunctor.range_le_of_algClosed_points` thus identifies the two
subgroup functors there. `IsClosedSubgroup.sourceIsoOfRangeEq` gives the
isomorphism of stabilizers and its commuting square.

The discrepancy of \(E\) at \(\sigma\) is conjugation by the image of
\(w u_\sigma\sigma(w)^{-1}\). Specialness supplies a point of \(L.I(q)\)
inducing the same conjugation there. Its image lifts to \(P.I\) by the
restriction identity. The two conjugations agree throughout the enlarged
subgroup by factoring off a central point again. Applying the square and
cancelling the closed inclusion of \(P.I\) proves inner descent for the
stabilizer isomorphism.

## Geometric adelic tests and rational points

Pull the subgroup equality back to an arbitrary test over the geometric
adeles, as in `CosetChart.stable_forget` in `RationalCosetQuotient`.
`baseChangePointsEquiv` transports local sections through \(e\), and
`CosetChart.chart_constant` identifies the conjugating section with the
pullback of `P.constantPoint w`. On the full geometric adelic test this
gives the wide-point membership equivalence. For an adelic point, its
extension is Galois fixed. `GeometricTransport.exists_adelicImage` descends
membership through the closed inclusion, and injectivity of extension gives
the asserted equality with the adelic image. The converse follows by
naturality of extension.

Finally, let \(v\) be the underlying test map and \(s=x\,\mathrm{extend}(g)\).
Apply the local equivalence to \(j(y)(v^*s)^{-1}\). The commuting square
sends \(j(y)\) to \(j_P(\psi(y))\), and naturality sends \(v^*s\) to the
pullback of `W.model.wide s`. With \(c=v^*j_P(w)\), the transformed test is
\[
 c\,j_P(\psi(y))\bigl(c\,v^*(W.\mathrm{model}.\mathrm{wide}(s))\bigr)^{-1}.
\]
This is the test defining `Corresponds` for the translated lift. The proof
uses `Presents` on each test and requires no global representative in \(G\).
