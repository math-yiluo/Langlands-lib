# A rank-one comparison for the residual count

On the canonical automorphic quotient let $S$ be a closed subspace with
trace-class compressions of every smooth compactly supported test. Fix a
compact open finite level $U$ and an archimedean frame $X$ spanning the
Lie algebra. Take a finite orthonormal family $e_i$ of smooth eigenrows for
the norm-one projection of the frame, with real eigenvalues $s_i$.
Write $P$ for orthogonal projection onto $S$ and $w_i=e_i-Pe_i$.
`HasRankOneTruncation` consists of four conditions.

* There are boundary vectors $b_i$ in a complex inner product space and
  positive rates $r_i$ with
  $(r_i+r_j)\langle w_i,w_j\rangle=\langle b_i,b_j\rangle$.
* The $b_i$ belonging to distinct thresholds $s_i+r_i^2$ are orthogonal.
* Each $Pe_i$ is fixed by $U$.
* A combination $\sum_i a_i w_i$ with $\sum_i a_i b_i=0$ satisfies
  `HasNegligibleBoundary` along each frame flow. It admits an approximation
  with norm error $o(|t|)$ by a vector orthogonal both to $S$ and its
  translate by the flow at time $t$.

`HasTraceClassCompressions.exists_rankOneBound` supplies $C\ge0$ and a
natural number $m$ independent of the family, the boundary space and the
rates. Under the four conditions, for $R\ge1$ and $s_i+r_i^2\le R^2$,
\[
 \# I\le \dim_{\mathbb C}\operatorname{span}\{b_i\}+C R^m.
\]
The dimension is expressed as the rank of the boundary synthesis map. This
is a comparison estimate. No assumption that the boundary rank is bounded
across families enters the proof.

The argument combines `CauchyTailGram`, `MixedFrameDerivative` and
`CompressedFrameCount`. Orthogonal projection splits the Gram matrix.
Boundary cancellation gives a subspace $V\subset S$ of dimension exactly
$\# I$ less the boundary rank. Every $v\in V$ has the form $Px$ with
$x=\sum_i a_i e_i$ and zero boundary value. The spectral combination
$z=\sum_i s_i a_i e_i$ satisfies
$\operatorname{Re}\langle z,v\rangle\le R^2\|v\|^2$ by the Gram estimate
and orthogonality of $z-Pz$ to $S$. The mixed derivative estimate yields
displacement at most $3R|t|\|v\|$. The projected vectors and hence $V$ are
fixed by $U$. The polynomial dimension bound for compressed tests now
applies at radius $3R$, and its constant absorbs $3^m$.
