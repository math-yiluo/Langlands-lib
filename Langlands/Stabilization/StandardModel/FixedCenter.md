# Vanishing for an infinite fixed center

Let $S=G^0g$ be a component. `fixed G g` is the subgroup of $Z(G^0)$
fixed by $g$. The module proves the vanishing case of the component
comparison of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8 when this subgroup is infinite.

Every element of the fixed center commutes with every element of $S$.
Consequently the fixed center embeds into the center of the centralizer
in $G^0$ of any $s\in S$. For elliptic $s$ the latter center is finite by
`EllipticLift.finite_Z`, so the empty set is an elliptic transversal in the
infinite case.

On the Weyl side, use the full normalizer representatives over $G$. Every
fixed central element normalizes the chosen maximal torus. Infinitely many
of these elements lie in one torus coset, giving infinitely many ratios in
the torus fixed by each representative over $S$. A nonzero determinant of
$w-1$ would give a finite fixed subgroup by `InfiniteCenter.fixed_finite`.
Thus all determinants vanish, and restriction to $S$ gives Weyl average zero.

`FixedCenter.reduce` combines this with the inner component argument.
It retains the torus comparison and `OuterFinite`, the comparison for an
outer component with finite fixed center and non-toral identity component.
