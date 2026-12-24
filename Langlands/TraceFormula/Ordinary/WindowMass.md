# Compact mass in a bounded spectral window

`WindowMassOn hG hs Y U W L` asks for a compact region of the canonical
quotient and a constant \(c>0\) such that every unit vector in \(W\) lying
in a discrete eigenblock of level \(U\) with \(\lVert s\rVert\le L\) has
squared mass at least \(c^2\) in that region. The eigenblocks use the
projection of \(Y\) to norm-one tangent directions. Both the region and
the constant may depend on the level and the bound. There is no
invariance or closedness hypothesis on \(W\).

The criterion is derived from `boundedRowsOn_finite`, the local Bessel
estimate `canonical_smoothing_bessel`, and the frame average estimate
`AgreesOnNormOne.average_le`. It gives a qualitative version of the
localization argument in `TwistedDiscrete.PolynomialCount`.

* `windowMassOn_of_finite` starts with finite-dimensionality of the
  algebraic sum of the intersections of the individual blocks with \(W\).
  Along a compact exhaustion the localized mass of a unit vector increases
  to one. The mass is continuous in the vector by `norm_indicator_sq`.
  Compactness of the unit sphere gives one cutoff retaining more than
  half the mass simultaneously on the entire sphere.
* `localized_smoothing_hilbertSchmidt` treats a compactly supported
  continuous probability density on the adelic group. Compact
  representatives of a compact region of the quotient give a uniform
  bound for the subgroup measure of the overlaps of the support. The
  Bessel estimate integrated over that region bounds the sum of the
  squared norms of the localized averages on every finite subset of a
  Hilbert basis. Thus the average followed by the cutoff is Hilbert–Schmidt.
* `boundedRowsOn_finite_of_windowMass` assumes compactness of \(U\) and
  `HasFrameKernels hs Y U`. Choosing a kernel at
  \(R=\max(1,(\sqrt L/c)^2)\) makes the error of averaging each unit
  eigenrow at most \(c/2\). The cutoff is a contraction, so the localized
  average still has norm at least \(c/2\). Compactness then forces each
  orthonormal family of these eigenrows to be finite. Orthogonality of
  distinct eigenblocks gives finite-dimensionality of the sum.

For a spanning frame, `mainTerm.finiteResidualRows_iff_windowMass`
applies these implications to the orthogonal complement of the cuspidal
submodule at all compact open levels and all \(L\ge1\). The equivalence
does not assert existence of such regions for the residual spectrum.
