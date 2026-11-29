# Trace class for smooth fixed-level cuspidal smoothing

Let \(F\) be a number field and \(G\) an affine, locally finite type,
connected reductive group over \(F\). Both results use a supplied
`ParabolicDynamicStatement` and a central morphism from a split torus to
\(G\) whose character restriction is injective with finite-index image.
The torus determines the positive rational quotient on which
`fullAEL2CuspidalSubmodule` is the cuspidal Hilbert space. The canonical
Haar measure on the norm-one subgroup is assumed right invariant, and
the action is integrated against `Measure.haar` on the full adelic group.

`smoothCuspidalIntegratedAction_isTraceClass` applies to an integrable
compactly supported test satisfying `IsAdelicTestFunction`. A closed
matrix realization of positive rank gives the Hilbert–Schmidt property by
`groupSchemeCuspidalConvolutionCompact`. The Dixmier–Malliavin
factorization in
`groupSchemeFullAEL2CuspidalSmoothTraceClass_of_convolution` expresses
the integrated action as a finite sum of products of such operators,
so it is trace class.

`FixedLevelCuspidalTraceClassStatement` applies this argument to the
operator at index zero of `adelicSmoothingAction`. The product of the
infinite and finite factor Haar measures must push forward to the ambient
`Measure.haar` along the inverse adelic splitting. The weight is the tensor
of a compactly supported continuous, plot-smooth infinite test and a
compact open finite-level indicator normalized by the finite Haar measure. Each
infinite slice is a scalar multiple of the infinite test. Left and right
invariance by the level follow from the subgroup indicator. These give
the hypotheses on an adelic test function for the trace-class result.
