# Discrete trace class from rank-one boundary values

Fix a connected reductive group, a maximal split torus, positive system and reflection data, and an Iwasawa compact $K$ for the minimal parabolic. Assume that the simple relative roots form the singleton $\{\alpha\}$. Use the canonical quotient, with the split centre removed, and write $\pi$ for its right action.

`HasRankOneBoundarySpectrum` is a sufficient spectral hypothesis at an open finite level $U$. It combines the following inputs to `RankOneResidualExpansion` and `RankOneBoundaryValues`.

* An orthonormal family $e_j$ of $U$-fixed discrete smooth eigenrows for the norm-one projection of the frame $X$, with real eigenvalues $s_j$. Its closed span contains the $U$-fixed discrete space orthogonal to the cuspidal submodule.
* Locally bounded measurable rational-invariant functions $f_j$ representing the pullbacks of the $e_j$ on the norm-one quotient. For a common base $T_0$ and strictly positive direction $v$, the normalized minimal constant terms have the single-exponential form in `HasRankOneBoundaryValue`, with rates $r_j>0$ and vectors $b_j$ in the boundary $L^2$ space.
* Boundary vectors with distinct $s_j+r_j^2$ are orthogonal. There are $D_0\ge 1$, $C\ge 0$ and a natural $k$ such that for every $R\ge 1$, all rows with $|s_j|\le R$ satisfy $s_j+r_j^2\le (D_0 R)^2$ and their $b_j$ lie in one subspace of dimension at most $C R^k$.

The dimension bound concerns the boundary span. The family of rows can be infinite. These spectral inputs are hypotheses of the criterion.

`HasRankOneBoundarySpectrum.expansion` assumes $K$ maximal compact and the image of $U$ contained in $K$. Choose $a>0$ so that $T_0+a v$ exceeds the regularity thresholds for both the Arthur projection ray and the tail formula. The shift lemma rescales $b_j$ by $e^{-r_j a}$, and the integral formula contributes a common positive scalar. Both changes preserve the orthogonality and dimension bounds. The base projection commutes with the image of $U$. The shifted orthogonality of the ray supplies the small-translate condition. This constructs `HasRankOneResidualExpansion` and trace-class compressions on the same complete subspace.

For an adapted frame with compact infinite subgroup, `canonicalTraceClass_of_rankOneBoundarySpectrum` deduces trace class of the canonical discrete integrated action for every integrable adelic test function, assuming these spectral inputs at each compact open level inside $K$. Intersect an arbitrary compact open level with the finite projection of $K$. Maximal compact factorization ensures that the new level maps into $K$. Apply the expansion and its eigenrow bound there. Every family fixed at the original level is fixed at the smaller one, so the same bound works for the original level. The result now follows from `residualCount_iff_canonicalTraceClass`.
