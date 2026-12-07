# Global nonzero cuspidal tests with inert cyclic-induction factors

`CyclicInductionAuxiliaryGlobalTestStatement` formalizes the choice of
auxiliary factors for the upper cuspidal trace in Henniart–Herb, §§8.3–8.4.
It takes a distinguished upper test with an open nonvanishing orbital
window, a cyclic extension and its transfer data, a supply of inert places,
and Haar measures at the finite completions. It returns a global tensor test
using the distinguished factor and two upper factors from compact matching
pairs. The two auxiliary places downstairs are distinct and avoid a prescribed
finite set and the distinguished place. The global operator on the quotient
by the positive scalar torus has cuspidal image and a nonzero trace.

`CyclicInductionAuxiliaryKernelGlobalTestStatement` lets the caller also choose the class of the
archimedean kernel. It has the same hypotheses together with a predicate `P` on
`ArchimedeanGL.SmoothCompactKernel L (r + 1)`. For every `g₀ ∈ GL_{r+1}(L_∞)` some kernel in `P`
must have nonnegative real values everywhere and positive real part at `g₀`. The conclusion is
the same with `P a` added for the archimedean kernel `a` of the global test. The matching
conditions in the conclusion concern only the two finite auxiliary places. To obtain an
archimedean matching test for the kernel of the global test, as the comparison of the two trace
formulas requires, it suffices to take for `P` a class of kernels that admit matching tests on the
induced group and to prove the positivity hypothesis for that class. The conclusion `P a` then
gives a matching test for `a`.
`cyclicInductionAuxiliaryKernelGlobalTest`
proves it, and
`cyclicInductionAuxiliaryGlobalTest` derives `CyclicInductionAuxiliaryGlobalTestStatement` from
it with `P = True`, using `exists_nonneg_kernel_pos`.

The proof excludes the finite set of ramified places when choosing each
prime. Primality of the extended ideal implies uniqueness of the upper place
by maximality of nonzero prime ideals of the ring of integers. Apply
`cyclicInductionInertAuxiliaryCompletionTest` at each of the two places
and prescribe the resulting upper factors with the distinguished test in
`exists_globalTest_trace_ne_zero_of_kernels` with the class `P`. The latter keeps the three local factors
unchanged when it constructs the global tensor test. The matching conditions
of the two auxiliary factors therefore hold for the resulting tensor.
