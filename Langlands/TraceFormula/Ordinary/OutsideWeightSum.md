# Sums of central weights in the matrix Lie algebra

The adjoint representation used for the normalizing factors on p. 42
of Arthur, *A stable trace formula I. General expansions*, acts on a
Lie subspace obtained from the two parabolics. This module supplies
the linear algebra for passing from a collection of central weight
spaces to their sum inside the ambient matrices.

Let $A_j$ be adjoint tests for one matrix L-group. Their spaces consist
of simultaneous eigenvectors of conjugation by the fixed centre, with
characters $\alpha_j$. If the characters are distinct, `Adjoint.independent`
proves independence of the spaces by intersecting the independent
eigenspace families for each central element and restricting to the Lie
subspaces. `weightSpan S` is the sum inside the matrices for indices in
$S$. `weightSpan_le_lie` puts it in the Lie algebra of any common ambient
group. By independence the sum for $S\setminus T$ is disjoint from the
sum for $T$. The modular law now gives `weightSpan_inter`, identifying
the intersection of two sums with the sum over their common indices.

For a finite family, `sumEquiv` identifies the product of the spaces
with their span by addition, using uniqueness of the components and
the finite sum description of the supremum. Let $g$ be the matrix of
an L-group element and $z$ in the fixed centre. `spanAction` restricts
conjugation by $gz$ to the span. On the $j$-th summand this is
$\alpha_j(z)\operatorname{Ad}(g)$, by the defining eigenvalue equation
and stability under $g$. Thus `euler_spanAction` identifies its Euler
polynomial with that of the componentwise action. The interpretation
of a particular span as a unipotent radical Lie algebra requires
separate root data.
