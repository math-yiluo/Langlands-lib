# Projected coroot bases in the twisted spectral expansion

This module constructs the index set $B_{P,\widetilde L}$ and its dual spectral coordinates from real height data. The source is W. Müller and S. Wakatsuki, [arXiv 2607.18870v3](https://arxiv.org/abs/2607.18870v3), Remark 7.1 and §8, printed pp. 11–13, including the notation for Theorem 8.1. The namespace is `Langlands.TraceFormula.TwistedDiscrete.TwistedCoroots`.

## Height quotient

Use a finite-dimensional real space $A=\mathfrak a_L$, a subspace $S=\mathfrak a_G$, and the endomorphism $t=\theta_L$ stabilizing $S$ with $t^n=1$ for some $n>0$. After projection from $\mathfrak a_M$ to $A$, the remaining relations are
$$R=S+(t-1)A.$$
The map `fixedEquiv` identifies $A^t/S^t$ with $A/R$ by inclusion followed by passage to the quotient. This description avoids choosing an inner product. With invariant Euclidean structures the average over the period is the orthogonal projection onto the fixed space.

In Lean, `mkQ_twist` and induction give equality of the classes of $x$ and all $t^j x$, hence of $x$ and its average. The geometric sum identities on the left and right show that the average is fixed and kills $(t-1)A$. It fixes each fixed vector and preserves $S$. Thus every class has a fixed representative, and a fixed vector in $R$ lies in $S$ by applying the average. The first isomorphism theorem gives `fixedEquiv`. Rank-nullity then gives `degree_add_fixedCentre`, namely
$$m=\operatorname{dim}(A/R)=\operatorname{dim} A^t-\operatorname{dim} S^t.$$
The degree is at most $\operatorname{dim}(A/S)$ and equals that ordinary degree when $t=1$.

## Ordered tuples and interpolation

The family `coroot` consists of the positive coroots already projected to $A$. `orderedBases` retains precisely the ordered $m$-tuples whose classes are a basis of $A/R$. For a finite family spanning $A$ modulo $S$, its image spans modulo $R$. The proof extracts an independent spanning subfamily and reindexes it by `Fin m`. This also handles the empty basis in degree zero.

For a retained tuple $\beta$, `coordinates` sends a linear functional to its evaluations on the $m$ basis vectors. Its inverse extends arbitrary coordinate values linearly. In particular `interpolation` constructs the unique functional taking the value $\mu_i(\beta_i^\vee)$ on the $i$th class, with each $\mu_i$ a functional on $A$. This is the linear interpolation step of §8. Determination of the adjacent walls in general position and the operator identity in Theorem 8.1 are separate from this construction.

## Diagonal heights of $\mathrm{GL}_3$

The namespace `GL3` gives a coordinate check of the derivative count discussed in Remark 8.2. Use $A=\mathbb R^3$ and the scalar line $S$. The ordinary quotient has dimension two by the surjective map to consecutive differences. The pinned contragredient acts by $(x,y,z)\mapsto(-z,-y,-x)$ and squares to the identity. Now $R$ is the kernel of $(x,y,z)\mapsto x-z$. For the reverse inclusion, write $(x,y,x)$ as the sum of $(x,x,x)$ and $(t-1)(0,(x-y)/2,0)$. Thus the twisted degree is one. The two simple coroots $(1,-1,0)$ and $(0,1,-1)$ are exchanged and have equal nonzero images. The dimension comparison concerns the height spaces alone.
