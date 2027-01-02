# Sobolev factors and multipliers in truncated spectral integrals

Arthur, *The invariant trace formula II. Global theory*, §6, proof of
Lemma 6.3, pp. 532–535, inserts an inverse differential operator into the
truncated Eisenstein pairing and differentiates the test. The part of the
argument needed in *A stable trace formula I. General expansions*, §3,
pp. 37–39, concerns noninvariant distributions on norm-one tests. Here
`TruncatedRows` separates the two operators on each Hilbert space. The
measure can include the finite sum over parabolics. `mass` is the trace
norm of the first factor in a chosen Hilbert basis. `integrand` is the
trace of its product with the second factor.

For a fixed truncation point, `MassBound` assumes almost everywhere trace
class, integrability of the trace norms and a bound on their integrals
summed over arbitrary finite sets of labels. `Represents` requires strong
measurability up to a null set and the integral identity for the given
polynomial. `MassBound.row` proves absolute integrability and the bound
by the integrated mass times a uniform operator bound for the second
factor. It uses `traceNormBounds` with the identity on the left, which
also works on the zero space. `MassBound.sum` sums these inequalities.

`Diagonal` controls the output coordinates of the differentiated action.
A coordinate either vanishes for the transformed action or is multiplied
by a Laplace value at a point in the Hermitian strip whose imaginary norm
is at least the label radius. This permits several infinitesimal characters
on the same axis. `Diagonal.opNorm` uses monotonicity of the Hilbert basis
coordinate norm. `Diagonal.zero` and uniqueness of polynomial continuation
show that an almost everywhere zero action for a label forces zero at the
truncation origin for every such multiplier.

`envelope` uses a finite-dimensional real inner product space with its
Borel measurable structure and an isometric group action. It assumes a
nonnegative strip width, a uniform action bound on the original test for
selected labels, and local finiteness of the radii where that action can
be nonzero on a set of positive measure. It also assumes the diagonal rule
and the truncated integral identity for the transformed tests at depths
at least $c(1+N)$, with $c\ge 0$ and $N>0$ the multiplier support bound.
The trace mass bound required at depths at least $c$ is $C(1+p(T))^m$
for a seminorm $p$ and $C\ge 0$. On the tail the operator bound gains the
factor $U$ from `TailBound`. Increasing the bound by $e^N$ and applying
`LabelPolynomials.envelope` gives exponential rate $1+m$. The truncated
trace formula, the Sobolev mass estimate, spectral support and the
multiplier action on the actual tests remain hypotheses.
