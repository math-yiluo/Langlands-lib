# Adjacent transition from a common base vertex

Fix `GalleryModels` and a split component of the parameter Levi. Consider
normalized operators $U,V$ from the model at $x$ to those at $y,z$,
respectively. Their multipliers are $c,e$ and their weights $b,d$.
Assume a `DynamicRankOneWall` from $y$ to $z$ with `Wall.Cover` and
suppose either $(x,y,z)$ or $(x,z,y)$ is distance additive.

For parameters $r,s$ agreeing on the valuation kernel of the wall Levi
as in `GalleryWallStatement`, `GalleryTransitionStatement` asserts
$$
 V(r)U(r)^{-1}=V(s)U(s)^{-1},\qquad
 c(r)e(s)=c(s)e(r),\qquad b(r)d(s)=b(s)d(r).
$$
The cross products allow the multipliers to vanish. In particular no
division by a singular scalar is involved.

These identities express the wall condition for ratios of normalized
intertwining operators based at a third parabolic. They follow from
`GalleryWallStatement` for the short step and `GalleryCompositionStatement`
for the path of additive distance.
