# Convolution tests for cuspidal smoothing moments

`adelicConvolutionSmoothingMoments` proves
`AdelicConvolutionSmoothingMomentsStatement` for a compact open finite level
and a bi-invariant finite test. The full adelic measure is the pushforward of
the product of the fixed infinite and finite Haar measures by the inverse of
`AdelicGroupPoints.split`. The initial archimedean smoothing function is
continuous and compactly supported. The two adelic tests have the normalized
level indicator and the finite test as their finite factors. Their
archimedean factors are the initial smoothing function and its convolution
power at index `k`, which uses `k+1` copies. The theorem assumes trace class
for the cuspidal action of the level test and deduces that both cuspidal
actions are Hilbert–Schmidt.

The convolution of the two tests has archimedean factor at index `k+1` and
the same finite test. Its cuspidal action equals the initial test action
multiplied by the `(k+1)`st power of the level action. The compressed quotient
operator has the corresponding identity with a bounded operator commuting
with the ambient level action. In the twisted application that operator is
the quotient action of the automorphism.

The proof uses `adelicSmoothingTraceClass` and the inclusion of trace-class
operators in the Hilbert–Schmidt class. `adelicSmoothingConvolution`
identifies the convolved test and gives its integrability through
`adelicSmoothingWeight_integrable`. For the ordinary action,
`adelicFixedLevelSmoothingPowers` identifies the product of operators. For the
compressed action the proof moves the level powers through the cuspidal
inclusion and applies `quotientL2FixedLevelSmoothingPowers` before projecting.

These identities supply compactly supported continuous convolution factors
with Hilbert–Schmidt cuspidal actions for the simple trace formulas used in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula*, Chapter 1, §4, printed pp. 43–44. The vanishing of radical
integrals for the second factor and elliptic support for the convolution are
separate hypotheses of those formulas.
