# Smooth archimedean kernels in the level trace comparison

For a number field extension of degree \(l+1\), the upper group is \(\mathrm{GL}_{m+1}\) and the lower group is \(\mathrm{GL}_{(m+1)(l+1)}\). `CyclicInductionSmoothLevelTraceComparisonStatement` gives integrability, trace-class operators with cuspidal image, and the common trace identity after spherical tests are inserted at a finite set of places outside the original level. The upper test has a smooth archimedean kernel.

`smoothLevelTraceComparison` uses the same finite level calculation for a whole smooth
archimedean kernel on the upper group. Its local factors are indexed by the infinite
places of the base. The hypothesis gives one trace comparison for matched compact tests
with simple geometric expansions at every enlarged level. At `s ∪ T`,
`cyclicInductionSmoothTensorTraceComparison` supplies the required expansions and gives
the trace identity. `upperLevelTest_eq_of_kernel` identifies the individual upper tests
with the restricted spectral tests while carrying the same archimedean kernel through
the equality.

## Source

The spherical expansions are those of Henniart–Herb, *Automorphic induction for GL(n)*, §8.10,
as stated in `GeneralLinearCuspidalSphericalExpansionStatement` and
`GeneralLinearDeterminantSphericalExpansionStatement`; the trace identity is Henniart–Herb
(1995), 7.7, in the form of `CyclicInductionTensorTraceComparison`. The insertion of spherical
tests at finitely many places and the bookkeeping of this module are internal to the Library.
