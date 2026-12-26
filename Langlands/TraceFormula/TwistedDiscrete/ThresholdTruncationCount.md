# Counting residual eigenrows with several boundary thresholds

Fix a finite level $U$, a frame $X$ at infinity, and a complete subspace $S$ of the canonical automorphic $L^2$ space. Write $P$ for orthogonal projection onto $S$. For a finite family of rows $e_i$ of eigenvalues $s_i$, `HasThresholdTruncation` asks for the following data.

* Each $Pe_i$ is fixed by $U$.
* There are tails $w(a,i)$ with $w(0,i)=e_i-Pe_i$ and a `HasThresholdExpansion` with finitely many thresholds. The rank of the synthesis map of $\sum_j b_{ji}$ is at most $D$.
* Along each frame flow $c$ some $A\ge0$ makes the tails $w(A|t|,i)$ orthogonal to both $S$ and its translate by $c(t)$ for all sufficiently small $t$.

`HasThresholdTruncation.exists_subspace` concerns orthonormal smooth eigenrows of the norm-one projection of $X$ with $s_i<R^2$ and $R>0$. Orthogonal projection gives a Gram splitting. Apply `HasThresholdExpansion.gram` and `HasThresholdTailGram.exists_subspace` to get the image of the kernel of the total boundary map under compressed synthesis. Its dimension is at least $\#I-D$. Its vectors are fixed by $U$. The spectral pairing inequality and the negligible boundary estimate for sums of modes give frame displacement bounded by $3R$ times the time magnitude and vector norm, by `MixedFrameDerivative`.

`eigenrowBoundOn_of_spanning` transfers a uniform count of finite selections of low rows in a spanning family to all orthonormal low rows in the specified subspace. The count forces the low index set to be finite. For any proposed orthonormal family, map coefficients of its linear combinations to the inner products with the low spanning rows. A combination in the kernel is orthogonal also to the higher rows by spectral orthogonality. Membership in the closed span implies it is zero. Injectivity gives the dimension comparison.

`HasTraceClassCompressions.eigenrowBound_of_thresholds` applies this argument to a spanning orthonormal family for the level-fixed discrete space orthogonal to cusp. Suppose the frame spans and $S$ has trace-class compressions of smooth compact tests. For every $R\ge1$, assume `HasThresholdTruncation` for every finite selection with $|s_i|\le R$, with $D=C R^m$ for common $C\ge0,m$. The preceding subspace bound at radius $2R$ and the compressed dimension estimate at radius $6R$ give a polynomial `EigenrowBoundOn` for the residual part. The set of thresholds and the boundary space may vary with the selection. This is a conditional count and requires the stated bound on the boundary rank.
