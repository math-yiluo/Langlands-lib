# Weighted operator limits on finite levels

`GalleryLevelStatement` assumes the nonarchimedean common Levi models, split component, compact, root set, Levi space and gallery arrangement of `GalleryTraceStatement`. Take normalized pairs from the vertex of $P$ to the vertices of the chambers $S$, with completed unitaries $N_S(x)$ and rational weights $m_S(x)$ in the prescribed coordinates. Let $p$ be the orthogonal projection onto a finite-dimensional subspace $V$ of the completed base model contained in the image of the original model.

For every $x$, the chambers
$$
 B_S(d) = N_S(x)^{-1}N_S(x+d)p
$$
are real analytic in operator norm at zero. Their sum with weights $1/\theta_S(d)$ converges in operator norm to $W$ as $d$ approaches zero through the common domain of the fractions. The sum without the projection converges on each vector $z\in V$ to $Wz$. This identifies the action on overlapping levels. In the central case $W=p$.

If $x$ is regular for all the pairs in the gallery, the same operator norm limit holds for the weighted sum of
$$
 \frac{m_S(x+d/2)}{m_S(x)} A_S(x)^{-1} A_S(x+d)p,
$$
where $A_S$ denotes the raw intertwiner on the regular locus, using `rawInv` and `raw` as in `GalleryRegularStatement`. For every bounded operator $I$ with $p I = I$, both $I$ and $W I$ are trace class. The trace of $W I$ equals the weight of the chambers $\operatorname{tr}(N_S(x)^{-1}N_S(x+d)I)$.

The operator comparison is derived from the canonical half shift of Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2. `BanachWeightStatement` gives convergence in the norm of projected operators, `GalleryHalfStatement` identifies the limit through continuous linear functionals, and `OperatorNormalizationStatement` connects it to the trace. No convergence in operator norm on the full unprojected model is asserted.
