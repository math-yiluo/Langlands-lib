# Descent of scalar factor sets

This is a cochain lemma for the central discrepancy in the argument of Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2, pp. 513–515. Its purpose is to distinguish the extension needed to describe a factor set from a possibly larger extension needed to split a torus. The proof uses the inhomogeneous cocycle equation and local unit cohomology.

## Descent along a quotient

Suppose that the arguments of a two-cocycle $c$ are constant on fibres of $d:G\to H$, in the sense that $c(g,j)$ depends only on $(d(g),d(j))$. In the identity

$$
g c(h,j)+c(g,hj)=c(gh,j)+c(g,h),
$$

take $g\in\ker d$ and compare with the identity for $1,h,j$. The last three terms agree, so $g$ fixes $c(h,j)$. This proves `cocycle_values_fixed` without any normalization hypothesis.

When $d$ is surjective and the values lie in the image of an injective equivariant coefficient map $i$, `descend_two` chooses lifts of the arguments and preimages of the values. Injectivity gives the cocycle equation downstairs. `two_map_eq` identifies the resulting map on classes using functoriality of the degree-two quotient.

## Units and torsion

For $K\subseteq L\subseteq M$ with $M/K$ finite Galois and $L/K$ normal, take $d$ to be restriction and $i$ the inclusion of multiplicative groups. The kernel invariants in $M^\times$ are precisely $L^\times$, giving `descend_unit_two`. Any common annihilator of the original values still kills the descended values by injectivity. Thus vanishing of all such classes over $L$ implies vanishing of the given class over $M$ by inflation (`two_zero_in_tower`).

Finally, `torsion_unramified_two` treats completions at a finite place with ramification index one in a Galois extension of number fields. The valuation exponent of every torsion value is zero since the integers are torsion free. The same lifting argument with the identity group map gives a cocycle of valuation units. Its class vanishes by `GaloisCohomology.isZero_H2_localUnits_of_ramificationIdx`, hence so does the image in the multiplicative group.
