# Trace class on the zero-height slice

`Langlands.Stabilization.Spectral.SliceTraceClassStatement` is an analytic implication for the Fourier coefficient at zero in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.1, pp. 1205–1206. Its hypotheses express a sufficient condition for applying the Fourier coefficient identity in `TwistedDiscrete.ProperLevi.Normalized`.

Let \(G\) have an s-finite measure \(\mu\) and a representation \(\rho\) by isometries on a complex Hilbert space \(H\) with almost everywhere strongly measurable orbits. Take a test \(F\) on \(G\times V\) with \(V\) finite-dimensional real Euclidean. Assume both the test and its partial height Fourier transform are integrable, and almost every height fibre is continuous at zero. Compress the height-twisted integrated operator composed on the right with a bounded operator \(U\) to a complete subspace \(W\). Denote the result at frequency \(p\) by \(T(p)\).

Assume `TraceNormBoundsStatement` in the indicated universes. For a Hilbert basis \(b\) of \(W\) indexed by a subset of \(W\), suppose every \(T(p)\) is trace class and its trace norm in \(b\) is bounded almost everywhere by one integrable function of \(p\). Then `FourierInput` holds. In particular the corresponding compression formed with the integrated restriction \(F(\cdot,0)\) is trace class and
\[
  \sum_j \int |\langle b_j,T(p)b_j\rangle|\,dp < \infty .
\]

The implication uses the ideal bound for multiplication by a contraction and Fourier inversion of individual matrix coefficients. The required frequency estimate remains a hypothesis.
