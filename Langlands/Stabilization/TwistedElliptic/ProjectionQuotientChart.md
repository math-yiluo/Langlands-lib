# Quotient charts in the transverse variables

`KernelParameters` records the hypotheses for passing from product
coordinates in a subgroup to quotient coordinates. The homomorphism
\(q\) is continuous and open. The family \(g\) starts at the identity,
lies in the kernel, and its image on every positive radius ball covers
all kernel elements in some neighborhood of the identity.
`kernelParameters_of_embedding` obtains this last condition from a
topologically embedded kernel with parameters mapping each such ball
to a neighborhood of the identity.

Consider a chart with parameters \((w,v)\mapsto g(w)l(v)\) as in
`ProjectionAdaptedChart`, with \(l(0)=1\). Its matrix map on the subgroup
is pulled back from a matrix map on the target. `Chart.exists_quotient`
constructs a chart on the target with parameters \(v\mapsto q(l(v))\).

To prove local injectivity, take \(v,v'\) close enough to zero that
\(l(v)l(v')^{-1}\), if in the kernel, equals \(g(w)\) for some \(w\)
inside the original chart radius. Such a bound follows from continuity of
the lift at zero and the local range hypothesis. Equality of the two
projections then identifies the original chart values at \((0,v)\) and
\((w,v')\), forcing \(v=v'\). Continuity follows by restriction. Openness
follows by thickening an open set of transverse parameters by an open
kernel ball within the chart radius and applying the two open maps.

Restricting the pulled-back matrices to \((0,v)\) gives strict
differentiability of the quotient matrix map in the new parameters.
Conversely the pulled-back matrices depend only on the transverse
coordinates. Uniqueness of the differential gives the factorization of
the full derivative, hence zero kernel tangents and the claimed equality
of transverse tangents. `Chart.kernel_tangent` also computes the kernel
tangents of a general matrix chart by differentiating its restriction to
\((w,0)\). These are the block conventions in `TraceDensityKernelBlock`.
