# Extending central distributions from compact open levels

`CentralSchwartzExtensionStatement` is a criterion for extending a formula
on tests of compact support modulo a subgroup to the central Schwartz
space of `Ordinary.CentralTest`. It combines the inductive limit topology
there with the truncation estimate of
`HarishChandraSchwartz.TestFunctions`. The application to characters is
that a formula for the trace can use a different finite-dimensional
space at each compact open level.

Let \(G\) be a topological group, \(C\) a subgroup, \(\zeta:C\to S^1\)
a homomorphism and \(\Xi,\sigma\) real functions on \(G\). Assume
\(\Xi>0\) and \(\sigma\) is continuous, invariant under left translation
by \(C\) and bi-invariant under a compact open subgroup \(K_0\).
For every real \(N\), assume \(\{\sigma\le N\}\subseteq CD_N\) for
some compact \(D_N\).

Take a Hausdorff complex topological vector space \(W\) with compatible
real scalar multiplication and locally convex over the reals. Let \(T\)
assign a value in \(W\) to each complex function on \(G\). Only its
values on central Schwartz tests of compact support modulo \(C\) matter.
Suppose that for each compact open \(K\) there is a continuous complex
linear map on the \(K\)-bi-invariant level agreeing with \(T\) on all
such tests of that level. Then there exists a unique continuous complex
linear map on `CentralSchwartz Ξ σ C ζ` agreeing with \(T\) on every
test of compact support modulo \(C\).

There is no compatibility hypothesis on the level maps outside this
support condition. Truncation at \(\sigma\le N\) works simultaneously
at all levels contained in \(K_0\), a cofinal collection of levels.
