# A trace bound on the locus of absolute summability

Müller–Wakatsuki, *Absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, §11, pp. 14–16, pass to a sum of finite-dimensional contributions in (11.2). `RegularizedSumEstimateStatement` isolates the operator estimate behind this passage and adds explicit measurability conclusions for integration. This file states the result without proving it.

For a countable family of finite-dimensional complex subspaces of a separable Hilbert space, `extendBlock` first projects orthogonally onto a subspace, applies its endomorphism and includes the result back into the space. `regularizedSum` sums those extensions with coefficients $u_j(x)^{-k}$ in operator norm. In the application $u_j=\mu_j^2$ and the right factor $R$ contains the differentiated test. The local weight is

$$w_j(x)=\frac{\dim B_j}{u_j(x)^k}\prod_i g_{ji}(s_i(x)).$$

Assume continuity of the coordinates, denominators, one-variable nonnegative factors and block endomorphisms. Assume $D_j\ge1$ and $D_j+\|x\|^2\le C u_j(x)$ with a common positive $C$, a product bound for each block norm, weak continuity of $R$ and a uniform bound $\|R(x)\|\le p$ with $p\ge0$. The parameter group has measurable opens. The subspaces need no orthogonality relative to one another for this estimate.

On the locus where $\sum_j w_j(x)$ converges, the statement gives operator-norm convergence and `RegularizedTraceBound` for the sum composed on the right with $R$. This includes trace class and a trace norm between zero and $p\sum_j w_j(x)$. It requires measurability of each weight and of the locus, and measurability after extension by zero of the operator trace, the trace norm, the basis trace and each complex diagonal in any Hilbert basis indexed in the universe of the space. The left modulus is $\sqrt{TT^*}$ as in `OperatorIdeals`.

This estimate leaves occurrence and completeness of the blocks, the differential identities, the construction of $R$ and almost-everywhere summability to separate results. It asserts no bounds for the totalized sum outside that locus. The factorial and projected covolume of the ordered term are external scalar coefficients.
