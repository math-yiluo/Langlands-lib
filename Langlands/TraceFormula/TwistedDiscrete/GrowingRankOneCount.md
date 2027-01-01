# Counting growing rank-one modes at a fixed threshold

Let $S$ be a closed subspace of the canonical automorphic Hilbert space.
Fix a finite level $U$ and an archimedean frame $X$. For a finite family
$v_i\in S$, boundary values $b_i$, complex rates $t_i$ and a common real
threshold $q$, `HasGrowingTruncation` asks for the following properties.

* The vectors and boundary values satisfy `HasRankOneGreenIdentity`, and
  the vectors are fixed by $U$.
* There are ambient Hilbert vectors $e_i,z_i$ satisfying
  `HasFrameSecondDerivative` for $X$. Their orthogonal projections to $S$
  are respectively $v_i$ and $(q-t_i^2)v_i$.
* When $\sum_i x_i b_i=0$, the part of $\sum_i x_i e_i$ orthogonal to $S$
  has negligible boundary along every directional flow of the frame, in the
  sense of `TruncationDisplacement`.

Suppose that compression of each smooth compact test to $S$ is trace class,
$U$ is compact open, and $X$ spans the archimedean tangent space. Then
`HasTraceClassCompressions.exists_growingBound` gives constants $C\ge 0$
and $m\in\mathbb N$ independent of the family and the threshold. For
$R\ge 1$, $q\le R^2$, distinct $t_i$ of positive real part and modulus at
most $R$, and all $b_i\ne 0$, the hypotheses above imply

$$|I|\le 8\dim_{\mathbb C}\operatorname{span}\{b_i\}+CR^m.$$

This is a conditional comparison. It leaves the construction of the
extensions, the Green identity and the bound on the boundary rank open.
In particular the ambient vectors need not be eigenvectors.

The proof uses `RankOneGreenIdentity` to find a subspace with zero boundary
and energy at most $q+(1+R)^4\le (5R^2)^2$ times the squared norm. Weak
frame differentiation passes to the corresponding linear combinations of
the extensions. Projecting the second member of each pair computes exactly
the shifted energy. `MixedFrameDerivative` now gives displacement at most
$15R^2|s|$ times the norm at time $s$. The polynomial dimension estimate of
`CompressedFrameCount` and the dimension inequality for the Green identity
give the bound.
