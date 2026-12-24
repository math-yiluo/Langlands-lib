# A partial product on an intersection of Lie spaces

Arthur, *A stable trace formula I. General expansions*, §3, p. 42,
uses the adjoint action on the Lie algebra of the intersection of two
unipotent radicals to define normalizing factors. This module derives
the corresponding Euler product from the weight decompositions of
two given matrix subspaces and meromorphic partial products for the
individual weights.

At a place $v$ outside the omitted set, `Satake.CentralTwist` requires
one element $z_v$ of the fixed centre whose selected weight values are
$q_v^{-i k_\beta t_\beta}$. Here $k_\beta$ is the weight's scale and
$t_\beta$ its real coordinate. When the selected characters are distinct
and their spaces span $H_v$, `Adjoint.actionOn` restricts conjugation
by $g_v z_v$ to $H_v$, where $g_v$ represents the given Frobenius
class. `denominator_eq_actionOn` applies the addition equivalence of
`OutsideWeightSum` to the twisted action of `OutsideAdjointChamber`.
Its Euler polynomial therefore agrees with the chamber denominator.
`Products.onSubspace` substitutes this polynomial at every place in
the partial product for the translated weight functions.

`span_intersection` treats two subspaces $X_v,Y_v$ expressed as sums
of subfamilies of one collection of distinct weights. Their intersection
is spanned by the common indices, by `Adjoint.weightSpan_inter` and
reindexing. `Products.onIntersection` applies the preceding product
formula with $H_v=X_v\cap Y_v$. The two weight decompositions, the
twists and the individual partial products are hypotheses. The result
does not assert their existence for general automorphic data.
