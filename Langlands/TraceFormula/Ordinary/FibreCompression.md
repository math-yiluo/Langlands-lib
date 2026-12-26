# Trace transfer on a branch of relative induction

The passage to (3.15) in Arthur, *A stable trace formula I*, §3, p. 49,
uses the integral of the weighted character of an intermediate Levi over
its twists relative to the ambient group. The following operator criterion
for that passage is derived here.

Write $T$ for the global operators and $U$ for the local ones. For a test
$f$ and global weight $A$, `WeightedOperators.Compresses` asks for bounded
maps $i$ from the local space to the global one and $p$ in the opposite
direction, a trace class operator $g$ on the local space, and the identities
$$
 T(f)=igp,\qquad pAi=U.\mathrm{weight},\qquad U(f)=bg.
$$
Here $b$ is a given scalar. Rectangular trace cyclicity moves $Ai$ and
$p$ across the trace, giving $\mathrm{tr}(Aigp)=\mathrm{tr}(gpAi)$.
A second application yields $\mathrm{tr}((pAi)g)$. Thus the local weighted
trace is $b$ times the global pairing, including when $b=0$.

The full and relative twist measures have separate normalizations.
For `X : D.FullAxes H W`, `X.chart K` carries `W.dξ K` to Euclidean
volume on `D.a K ⊓ X.zᗮ`. Independently, `D.NormalizedAxes` requires
`D.parameter h` to carry `P.axis h` to Euclidean volume on
`D.a M ⊓ (D.a K)ᗮ` for every $h:M\le K$. Thus for $k:K\le N$ the
orthogonal sum `X.join k` sends `P.axis k × W.dξ N` to `W.dξ K`
with Jacobian one.

`IntertwiningData.BranchCompression` separates two cases at a fixed first
twist $\xi$ and the corresponding branch $\pi$. For $K<N$ and almost
every second relative twist $\psi$ in `P.axis k`, `FullAxes.FibreCompression`
requires the factorization for almost every ambient twist $\tau$ in
`W.dξ N`. It also requires $\int b(\tau)\,d\xi_N(\tau)=1$ for this
fibre. Integrating first in $\tau$ therefore gives the global pairing
at the joined relative parameter. `BranchCompression.integral` then
applies `FullAxes.proper_eq` to identify the integral in $\psi$ with
the weighted character of $\pi$.

For $K=N$, `SpectralOperators.ordinaryOp` packages the ordinary action with
identity weight. Compression uses $b=1$. The second relative axis is a
singleton of mass one and `join_self_right` removes its zero coordinate.
The existence of the operator factorizations and the normalized scalar
function is an input to this argument.
