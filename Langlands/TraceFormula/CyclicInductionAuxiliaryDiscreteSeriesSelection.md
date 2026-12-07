# Discrete-series selection with two inert cyclic-induction factors

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)* (1995), §8.7, printed p. 175, uses a nonzero global cuspidal trace
to obtain one cuspidal representation detected by every local factor. The
pseudo-coefficient at the distinguished upper place identifies its local
component. The determinant-slice selection premise in
`CyclicInductionAuxiliaryDiscreteSeriesSelectionStatement` identifies the
component up to a unitary unramified determinant twist.

The proof transports the inducing representation to the distinguished
completion via the given bicontinuous ring isomorphism. Pullback along the
inverse group isomorphism preserves irreducibility and square integrability
modulo the centre, so the local selection premise supplies a test and an open
window of nonzero orbital integrals. `cyclicInductionAuxiliaryGlobalTest`
uses the window to choose two unramified inert places and a global tensor
with matching factors at both. `cyclicInductionAuxiliaryGlobalSummand`
extracts a single cuspidal presentation with nonzero character on each
prescribed finite factor. Haar rescaling preserves that nonvanishing for the
given local measures. At the distinguished place, the component is
unitarizable and generic, so the selection premise yields the stated twist.

`CyclicInductionAuxiliaryKernelDiscreteSeriesSelectionStatement` is the same
selection with a prescribed class `A` of archimedean kernels. Its extra
hypothesis is that for every `g₀ ∈ GL_{r+1}(L_∞)` some smooth compactly
supported kernel in `A` takes nonnegative real values everywhere and has
positive real part at `g₀`. Its conclusion also states `A a` for the
archimedean kernel `a` of the selecting global test. The statement gives no
archimedean matching by itself: it only transmits membership in `A`. For
the comparison at infinity, take `A` to be a class of kernels that admit
matching tests on the induced group, and verify the positivity hypothesis
for that class. The selected kernel then admits a matching test because
`A a` holds. The Library result `cyclicInductionInfinitePositiveKernels`
(module `Langlands.BaseChange.CyclicInductionArchimedeanKernel`) supplies
products of matched archimedean tests that are nonnegative everywhere and
positive at any given point.
`cyclicInductionAuxiliaryKernelDiscreteSeriesSelection` proves it by the
argument above, with `cyclicInductionAuxiliaryKernelGlobalTest` in place of
`cyclicInductionAuxiliaryGlobalTest`.
`CyclicInductionAuxiliaryDiscreteSeriesSelectionStatement` is the case where
`A` holds for every kernel: `cyclicInductionAuxiliaryDiscreteSeriesSelection`
derives it from `cyclicInductionAuxiliaryKernelDiscreteSeriesSelection`, with
`exists_nonneg_kernel_pos` supplying the positivity hypothesis.
