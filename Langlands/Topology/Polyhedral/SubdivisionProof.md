# Common affine cuts and the relative Euler formula

`Langlands.Topology.Polyhedral.subdivision` proves `SubdivisionStatement` from
`Langlands.Topology.Polyhedral.Subdivision`, with no additional hypotheses.
The proof uses the one-cut construction of `Langlands.Topology.Polyhedral.Cut`
and separates pairs of open faces by affine forms. It constructs a
subdivision by any finite set of forms and, for two complexes of equal
support, a common subdivision by the same forms on both sides. The relative
Euler identity then follows for every subdivision.

## Separating open cells

`separate_zero` finds a linear functional strictly negative on the relative
interior of a convex set missing zero. If its affine span misses zero, use
`geometric_hahn_banach_closed_point` on that closed affine span. Otherwise
the affine span is its own direction space. Apply
`geometric_hahn_banach_open_point` to the interior in this subspace and
extend the functional along a linear retraction of the ambient space.

For distinct open faces $U,W$ of one complex, the convex difference $U-W$ misses zero.
`Complex.Face.sub_region` shows that every $x-y$ in the difference is a
relative interior point. Starting at a relative interior point $u-v$ of
the difference, extend both rays from $u,v$ through $x,y$ a little inside
the respective open faces (`extend_region`). Subtracting at a common
parameter yields the desired open segment. Thus a functional $l$ satisfies
$l(x)<l(y)$ for every pair. Its maximum $m$ on the compact closure of $U$
satisfies $l(x)\le m\le l(y)$ by density. The signs of $l-m$ at $x$ and
$y$ must differ, even when the closures meet. `Complex.separating_family`
takes the image of the finite set of ordered pairs of faces, choosing such a
form for distinct faces and the zero form on the diagonal.

## Comparing subdivisions

`Refines.Balanced.fiber_sum` regroups the sum on a composite carrier fibre
according to the intermediate face. If the finer refinement is balanced,
each inner sum gives the intermediate sign. This proves closure of balance
under composition. `Refines.ByCuts.insert` intersects a region specified by
a finite set of sign conditions with the single extra sign determined by the point.
Induction using `Complex.cut_balanced` gives `Refines.finite_cuts` for any
finite set of forms, starting with the identity for the empty set.

Use the union of two separating families to cut both complexes. The sign
vector of any point determines its original open face in each complex, so
each new region consists of all points of that sign vector in the support
(`Refines.ByCuts.global`). Equal supports give equal regions through each
point, hence equal closed cells by taking closures. `Refines.common` gives
a single complex with both balanced refinements.

For any subdivision $r$ of $K$ by $L$, write $g$ and $h$ for the carrier
maps from the common cut $M$ to $L$ and $K$, respectively. Then
$h = r.\mathrm{carrier}\circ g$ by uniqueness of the carrier. For each face
$F$ of $K$, grouping the fine faces by their images in $L$ gives
$$
\begin{aligned}
(-1)^{\dim F}
  &= \sum_{h(C)=F} (-1)^{\dim C} \\
  &= \sum_{r.\mathrm{carrier}(D)=F}\ \sum_{g(C)=D}(-1)^{\dim C} \\
  &= \sum_{r.\mathrm{carrier}(D)=F}(-1)^{\dim D}.
\end{aligned}
$$
The first equality uses balance over $K$. The last two together are
`Refines.Balanced.fiber_sum` applied to balance over $L$ and the subdivision
$r$. This proves `Refines.balanced`, including the cases of empty support
and lower-dimensional cells.
