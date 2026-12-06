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
