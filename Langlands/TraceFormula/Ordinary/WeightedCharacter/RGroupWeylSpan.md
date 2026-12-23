# Spanning the smooth commutant by Weyl operators

Let $U$ be a `WeylAction` of a finite group $W$ on a complex inner product space $V$. For $v,y\in V$ define

$$
D_{v,y}(x)=\sum_{a\in W}\langle U_a y,x\rangle U_a v,
$$

where the inner product is linear in its second argument. `WeylAction.rankSum` uses the full sum, including any repetitions in the projective action.

`WeylSpanStatement` asserts that every linear endomorphism of $V$ commuting with all $D_{v,y}$ lies in the complex span of the $U_a$. No completeness of $V$ or boundedness of this endomorphism is required.

For the second assertion take a topological group $G$ with a compact open subgroup, measurable multiplication and measurable open sets, a left invariant measure $\mu$, and weights $\Xi,\sigma$ satisfying `L2Weights` for $\mu$. Let $\rho$ be an admissible representation of $G$ on $V$ with `HasTemperedCoefficients` for these weights. If each $D_{v,y}$ is the action of some function in `Space Ξ σ`, every self-intertwiner of $\rho$ belongs to the span above.

This is an internal criterion for the spanning hypothesis in `WeylBasisStatement`. It separates the algebra of rank-one sums from the problem of producing Schwartz functions with specified actions. Linear independence of representatives of the scalar cosets is a separate issue.
