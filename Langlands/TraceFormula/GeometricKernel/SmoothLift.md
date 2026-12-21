# Smooth mass-one lifts

For a connected reductive group over a number field,
`GeometricKernel.Adelic.smoothWeight` chooses a continuous compactly
supported weight \(w\) on the positive split centre, with integral one
for `positiveCentreHaarMeasure`. The same choice works for every test.
If \(f\) is an `AdelicGroupPoints.IsAdelicTestFunction`, then so is the lift
\[
 g=zn\longmapsto w(z) f(n), \qquad n\in G(\mathbb A)^1.
\]
By `average_fibreLift` in `GeometricKernel.NormOne`, the central average
is the pullback of the norm-one restriction of \(f\).

This is an internal construction for applying geometric polynomiality to
norm-one restrictions. It uses the following properties of the adelic
product decomposition.

1. Choose coordinates on the canonical split torus by reindexing a
   splitting by a lifted finite ordinal. The explicit `normOneProjection`
   agrees with `canonicalNormOneProjection`, since the remaining factor
   lies in the canonical positive centre. Apply `normOneProjection_pair`
   and `contMDiff_infiniteNormOneProjection` from
   `Global.AdelicNormOneProjectionSmooth`. On each finite fibre the
   projection preserves the finite coordinate and acts on the infinite
   coordinate by a smooth map \(p\).
2. Restrict a nonnegative smooth bump at the infinite identity to the
   centre via the infinite coordinate. Its support has compact closure.
   Indeed, central points here have trivial finite coordinate, so the
   image of the compact bump support under infinite inclusion followed
   by central projection contains the restricted support. The integral
   is positive by continuity and the value at one. Divide by this
   integral to get a normalized weight.
3. On a finite fibre the infinite component of the central projection
   is \(x p(x)^{-1}\). The lifted slice is the product of the scaled
   bump composed with this map and the original slice composed with
   \(p\). This proves smoothness in the plot formulation. Intersecting
   the two finite stabilizers with a compact open subgroup gives a common
   finite stabilizer of the lift, since its image is norm-one and
   commutes with the centre. Continuity and compact support follow from
   the corresponding lemmas for `fibreLift`.
4. `exists_support_fibreLift` gives one ambient compact support bound
   for all lifts with a fixed compact bound on the norm-one support.
   Take the image of the product of the weight's closed support and
   the specified compact set under the inverse coordinate map.
