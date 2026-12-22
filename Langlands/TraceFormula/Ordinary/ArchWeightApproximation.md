# Simultaneous approximation by weights with finite translation span

In the archimedean Hecke space one imposes left and right compact
finiteness alongside the central character and support conditions of
Arthur, *A stable trace formula I*, §1, pp. 13–14 of the retained PDF.
When averaging over the two compact factors, one weight needs to work
for several derivatives at once. This module gives the topological
argument for an arbitrary family of continuous kernels.

For a compact Hausdorff group $H$ with probability Haar measure $\mu$,
a topological space $Y$, and continuous $F_i:H\times Y\to\mathbb C$,
`Arch.kernelAverage` gives
\[
    A_i(a)(y)=\int_H a(k)F_i(k,y)\,d\mu(k).
\]
`Arch.mem_closure_finite_kernelAverage` puts $(F_i(1,\cdot))_i$
in the closure of the tuples $(A_i(a))_i$ for weights in
`CompactRepresentativeWeights.finiteWeights`. The topology is the
product of the compact-open topologies. Thus one can prescribe uniform
accuracy on any finite list of indices and compact sets.

The proof first uses an arbitrary compact Hausdorff parameter space
with a finite Borel measure positive on nonempty opens. For a point $x$,
take the normalized weights of `CompactSmoothApproximation` supported
in shrinking neighborhoods of $x$. On a compact $L\subset Y$ the error
for a kernel is bounded by the supremum of
$|F_i(k,y)-F_i(x,y)|$ for $k$ in that neighborhood and $y\in L$,
since the weight and its absolute value both have integral one.
Continuity of $k\mapsto F_i(k,\cdot)|_L$ gives convergence in each
coordinate. The average depends continuously on the weight by currying
the integrand and using the continuous map from continuous functions
to $L^1$ followed by integration. Thus the same closure contains the
limit if the allowed weights are restricted to any dense subset.
`CompactRepresentativeWeightDensity` supplies this density for the
group case at $x=1$.
