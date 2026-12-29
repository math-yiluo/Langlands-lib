# The range of extension by the outside unit

Arthur, *A stable trace formula I. General expansions*, §1, pp. 13–15 and §2, pp. 24–25, describes the central adelic Hecke space as the image of the norm-one Hecke space under central projection. He embeds the space at $V$ into it by multiplying by $u^V$. Here the norm-one space uses restrictions of adelic Hecke functions as in `NormOneTest`. The central adelic space is `AdelicDiscrete.Tests`, the finite direct sum of the ranges of the component projections.

Fix a level $L$ of a discrete system. `unitEquiv` identifies `L.Tests` with the subspace `L.unitSpace` of the central adelic space. By `mem_unitSpace` this is precisely the space of functions satisfying `HasUnitOutside` on each component. The two conditions concern the projected function $g$ on $G(\mathbb A)^Z$.

* If $g(x)\ne 0$, then $x^V \in K^V Z^V$.
* For $k\in K^V$, one has $g(xk)=g(x)$.

This gives an intrinsic description within the projected Hecke space at a fixed set of places. There is no level or support condition on the chosen preimage of $g$. The characterization uses the image description of the central Hecke space throughout. It makes no assertion about arbitrary continuous tests with compact support modulo the centre.

For one component, the forward implication of `mem_adelic_range` follows from `Enlarges.support` and `Enlarges.right_mul` at the identical level. For the converse, restrict $g$ to the coordinates at $V$ by inserting the identity outside $V$. In `extend_restrict`, if $x^V=kz$ with $k\in K^V$ and $z\in Z^V$, the local part $x_V$ lies on the required height domain because $k$ has height zero. Central equivariance and right invariance give

$$
g(x)=\zeta(z)^{-1}g(x_V,1).
$$

Off this product both sides of the extension identity vanish. Choose any norm-one Hecke preimage. Its projected restriction is a continuous central test with compact support modulo the local centre by `levelSlice_mem_continuous` for a closed adelic height domain. In a discrete system `DiscreteCoverage.closed` proves this hypothesis from the induced torus. The extension identity therefore places the restriction in `CentralDatum.Level.space`. Taking the finite product gives `mem_unitSpace`, and componentwise injectivity gives the linear equivalence.
