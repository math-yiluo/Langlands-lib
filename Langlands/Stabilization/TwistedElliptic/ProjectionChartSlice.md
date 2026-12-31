# Projection slices from product coordinates on trace charts

The local part of `Enlargement.InnerProjection.Comparison.LocalSlices` uses
images of one-place tubes and, on the rational side, their inverse images
under the two subgroup inclusions. This module derives a criterion for
those sets to satisfy `HasSlice`, using `hasSlice_param` from
`ProjectionBoxAssembly`.

The linear equivalence `splitParameters` uses `finSumFinEquiv`, the same
ordering as the matrix `kernelBlock`. It separates the kernel variables
from the quotient variables. The standard vectors in the two blocks map
to standard vectors in the corresponding factors. For a positive radius
the sup norm ball splits into the two balls of that radius, by the
coordinate criterion for a strict norm bound. This applies also when one
of the two index sets is empty.

`Chart.preimage_tube_one` evaluates a tube thickened by the singleton
identity. Pulling back along an injective inclusion gives the image of
the parameter ball if evaluation of the chart factors through that
inclusion. In `hasSlice_tubes` the resulting source map is
\((w,v)\mapsto i(u(w)) f(v)\), and the target map is \(v\mapsto p(f(v))\).
Evaluation is injective on the target chart subgroup, so for small radii
the chart embedding makes the latter map injective on the ball. The ball
splitting and `hasSlice_param` now identify each fiber over the target
tube using the same set \(u(B_r)\) in the kernel group. This uses
injectivity of \(i\) and triviality of \(p\circ i\).

`kernel_ball_eventually` gives the independent neighborhood and compactness
conditions on this kernel set when the parameter field is proper and the
kernel chart is an open embedding near zero sending zero to the identity.
The image of the closed ball is a compact closed bound for the closure.
