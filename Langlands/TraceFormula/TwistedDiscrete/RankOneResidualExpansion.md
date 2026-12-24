# From a rank-one residual expansion to discrete trace class

Fix a compact open finite level $U$ on the canonical norm-one automorphic
quotient, a frame $X$ at infinity and a complete subspace $S$ of the Hilbert
space. Write $P$ for orthogonal projection onto $S$.
`HasRankOneResidualExpansion` asks for an orthonormal family of smooth
eigenrows $e_i$ of the projected frame with real eigenvalues $s_i$. Its
closed span must contain the level-fixed discrete space orthogonal to the
cuspidal space. Each $Pe_i$ must be fixed by $U$.

The remaining hypotheses describe the boundary of the truncation.

* The tails $w_i(a)$ start at $w_i(0)=e_i-Pe_i$. They satisfy
  `HasExponentialTails` with boundary vectors $b_i$ and rates $r_i>0$.
  Thus their pairings at cutoffs $a,c\ge0$ are the integrals of
  $e^{-(r_i+r_j)t}\langle b_i,b_j\rangle$ over $t>\max(a,c)$.
  Distinct values of $s_i+r_i^2$ give orthogonal boundary vectors.
* For every directional flow in the frame there is $A\ge0$ such that
  for all sufficiently small times $t$, every $w_i(A|t|)$ is orthogonal
  to $S$ and to its translate at time $t$.
* For $R\ge1$ the indices with $|s_i|\le R$ satisfy
  $s_i+r_i^2\le (DR)^2$, and their boundary vectors lie in a subspace
  of dimension at most $C R^m$, for fixed $D\ge1$, $C\ge0$ and $m\in\mathbb N$.

`HasRankOneResidualExpansion.eigenrowBound` derives a polynomial bound for
arbitrary finite orthonormal families of residual eigenrows at this level
if the frame spans and $S$ has trace-class test compressions.
For each finite subfamily below the cutoff, `ExponentialTailStrip` gives
both the Gram formula and the negligible boundary error by cancellation
in a strip. The comparison in `RankOneTruncationCount` bounds the size by
$C R^m+K(DR)^k$ since boundary synthesis has image in the indicated
subspace. This uniform bound rules out an infinite index set below the
cutoff by testing embeddings of arbitrarily large finite sets.

Any residual eigenrow below the cutoff belongs to the resulting finite
span. Indeed, remove its orthogonal projection onto that span. The
remainder is orthogonal to the low rows by projection and to all high
rows by eigenvalue orthogonality and orthonormality. It lies in the full
closed span, hence vanishes. Linear independence now bounds any such
family by the size of the low index set.

For an adapted frame with compact subgroup,
`canonicalTraceClass_of_rankOneResidualExpansion` applies the residual
count criterion of `ResidualTraceClass` to obtain `CanonicalDiscreteTraceClass`.
The truncation space and expansion may vary with the level. Their existence
is an input to this implication.
