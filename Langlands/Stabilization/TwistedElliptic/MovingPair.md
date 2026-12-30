# Projecting the relative pair

`movingPairComparison` proves `MovingPairComparisonStatement`.

For a resolution `R`, a `MovingPair` is a factorization
\(T_{\rm sc}\xrightarrow q Q\xrightarrow d V\) of \(vr\), with an
anisotropic torus \(K\) mapping to \(T_{\rm sc}\) by \(k\). We require
exactness of
\[
  1\longrightarrow C(K)\xrightarrow{k} C(T_{\rm sc})
   \xrightarrow{q} C(Q)\longrightarrow 1
\]
for the adelic class groups of `AdelicCohomology`.
This internal construction combines the image description in `DegreeOneImage`
with the anisotropic vanishing argument of `ResolutionImage`. It allows a
second anisotropic torus to be removed on the relative side of the comparison
in Labesse (2004), proof of Lemma IV.1.3, p. 511.

In the shifted conventions of `EllipticIndex`, `projection` gives the map
from \([T_{\rm sc}\to T]\) to \([Q\to V]\) induced by \((q,v)\) after
applying \(C\). If \(S_{\rm sc}\) is anisotropic, `ker_projection` identifies
the kernel on degree-zero classes with the image of `shiftedInclusion`.

* By `range_eq_toralImage` every element of that image is represented by
  \((1,b,1)\) with \(v b=\partial c\). Its projection is the boundary of
  \((1,c)\).
* Conversely, suppose the projection of an ambient cycle is the boundary
  of \((u,c)\). Lift \(u\) through a set-theoretic section of \(q\) and
  divide the image of the ambient cycle in \([T_{\rm sc}\to V]\) by the
  boundary of the lifted pair. The middle cochain becomes trivial and the
  first coordinate takes values in the kernel of \(q\). `boundary_of_kernel`
  lifts this coordinate through \(k\). Injectivity preserves the cocycle
  equation, and composition with an inverse on the image preserves local
  constancy. `Adelic.vanishesTwo_classes` kills the resulting two-cocycle
  in \(C(K)\). This proves `lift_boundary`. The ambient class thus maps to
  zero already in the shifted pair of `DegreeOneImage`, so `degreeOneMap_ker`
  proves the required inclusion.

A `Comparison` consists of transports on the ambient and projected pairs
that are bijective on the two nontrivial terms. They commute with the two
projections, including the first corrections `U` for the Galois actions.
`Comparison.commutes` checks the induced square on cycles. The other
corrections have trivial source. `Transport.onH0_bijective` gives bijections
on classes. The ambient equivalence then identifies the projection kernels
and hence the images of `shiftedInclusion` when both covering tori
\(S_{\rm sc}\) are anisotropic. `Comparison.d_eq` takes the cardinalities
of the isomorphic quotients.
