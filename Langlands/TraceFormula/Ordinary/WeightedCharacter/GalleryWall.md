# The valuation kernel of a wall

In `GalleryModels`, let $x,y$ be vertices joined by a `DynamicRankOneWall`.
Fix a split component of the parameter Levi $L$ and suppose `Wall.Cover`
holds for the chosen compact subgroup and this wall. Write $f:L\to M$
for the map into the intermediate wall Levi, and $f_*$ for the induced
map of valuation image lattices.

Take arbitrary continuations in the two directions with a common real
normalization `GalleryModels.Normalized`. The assertion of
`GalleryWallStatement` is that for real parameters $r,s$ satisfying
$$
\ell_k(r)=\ell_k(s)\quad\text{for every } k\in\ker(f_*),
$$
the multiplier, the normalized isometry and the weight at $r$ agree
with their values at $s$. Here $\ell_k$ is `galleryCoordinate`.
There is no regularity condition on $r,s$.

This is the wall dependence needed for normalized transitions. It is
derived from the single coordinate of `WallCompactStatement` and the
translation criterion `RealWallStatement`. Testing the entire kernel
makes the assertion independent of the choice of generator.
