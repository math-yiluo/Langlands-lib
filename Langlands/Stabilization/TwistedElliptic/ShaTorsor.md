# The adelic kernel as a Hasse kernel

For a smooth connected affine group scheme \(G\) over a number field \(F\)
in `Type`, `ShaOne.hasseEquiv` identifies the locally constant Galois
cohomology classes killed over \(\bar F\otimes_F\mathbb A_F\) with
`NumberFieldHasseKernel F G`. The latter consists of torsor classes
trivial over each completion. `ShaOne.galoisClass_hasseEquiv` identifies
the underlying Galois class, and `ShaOne.card_eq_hasse` gives equality
of `Nat.card` without an assumption of finiteness.

The forward map is the embedding `ShaOne.toHasse` from `ShaLocal`.
For the reverse inclusion, start with a locally trivial scheme cocycle
\(\xi\) on the algebraic closure cover. The construction in
`GroupScheme.CocycleTorsor` gives a torsor \(X\) with a geometric point
\(u\) satisfying
\[
  \xi(a,c)\cdot c^*u=a^*u .
\]
As in `NumberFieldTorsorHasseReduction`, each local trivialization
descends to a point of \(X\) over the corresponding completion.
The torsor is smooth and affine. Its geometric connectedness follows
from that of \(G\) by the torsor shear isomorphism, as formalized in
`AlmostAllPlacesTorsorPoints.geometricallyConnected_of_isIso_leftSMul`.
[`Global.nonempty_numberFieldAdelePoints_of_local`](../../Shimura/PEL/HarrisKottwitzAdelicTransporterPoints.md)
supplies an adelic point \(x\).

Over \(\bar F\otimes_F\mathbb A_F\), write \(a,b\) for the two projections
of spectra and \(s\) for the morphism induced by \(\sigma\otimes 1\).
Let \(g\) be the unique element carrying \(b^*x\) to \(a^*u\).
Since \(s\) fixes the adelic projection, \(\xi(a,a\circ s)\sigma(g)\)
also carries \(b^*x\) to \(a^*u\). Uniqueness and cocycle naturality give
\[
  \operatorname{diag}(\xi(1,\sigma))=g\,\sigma(g)^{-1}.
\]
This proves `ShaOne.coboundary_of_locallyTrivial`.

Finally `NumberFieldHasseKernelGaloisLevel.exists_level` supplies a
cohomologous representative refined from a finite Galois extension.
Local triviality is preserved, and the refined cocycle has locally
constant values. The resulting class is in `ShaOne G`. Its image is
the original torsor class by injectivity in `numberFieldHasseKernelGalois`.
