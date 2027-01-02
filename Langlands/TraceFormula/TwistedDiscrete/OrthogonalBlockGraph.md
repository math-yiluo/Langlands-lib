# Graph closure on orthogonal level blocks

Müller–Wakatsuki, *Absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, §11, pp. 15–16, insert opposite powers of the elliptic operator before (11.2). `OrthogonalBlockGraphStatement` states the corresponding domain argument for orthogonal sums. This is an auxiliary result formulated here, without proof.

Let $B_j$ be pairwise orthogonal finite-dimensional subspaces of a complex Hilbert space $H$, and write $L$ for their closed span. Given endomorphisms $A_j$ of these spaces, `closedBlockGraph` takes the closure in $H\times H$ of the linear span of all pairs $(v,A_jv)$ for $v\in B_j$. No common bound on $\|A_j\|$ is assumed.

The statement identifies membership of $(y,z)$ in this graph with $y,z\in L$ and the equations $P_j z=A_jP_j y$ for all the orthogonal projections $P_j$ onto $B_j$. It also asserts uniqueness of $z$. The conditions on both vectors matter when $L$ is a proper subspace, for example the fixed space of a level.

For $\mu_j\ge1$, suppose a bounded operator $T$ on $H$ acts on each block by $(\mu_j^2)^{-k}A_j$. If $(y,z)$ lies in the closed graph of `blockPower` for exponent $2k$, the pair $(y,Tz)$ must lie in the closed graph for $A$. Application to a tested operator requires a separate proof of the elliptic domain condition and of the existence of the bounded regularized sum.
