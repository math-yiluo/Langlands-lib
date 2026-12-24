# Affine transport of polyhedral subdivisions

`Langlands.Topology.Polyhedral.AffineEquiv` imports `Subdivision`. It develops
the change of coordinates for the geometric model in `Basic`. Here $V,W$ are
finite-dimensional real normed spaces and $e : V \simeq_a W$ is an affine
equivalence. In particular the origins chosen to represent the affine spaces
need not correspond.

## Complexes and faces

`Complex.map K e` has closed polytopes $e(A)$ for $A$ in the closed family of
$K$. Affine images preserve convexity and the map is continuous in finite
dimension. Injectivity identifies intersections and permits an open segment
in the image to be pulled back to the original segment, by Mathlib's
`image_openSegment`. Thus extremality is preserved (`extreme_image`).
Applied to singletons in both directions, this also identifies the vertices
(`vertices_image`). `AffineEquiv.intrinsicInterior_image` gives the exact
relative interiors and hence coverage.

`map_refl` and `map_trans` give the identity and composition laws. `support_map`
and `map_restrict` identify the image of the union and the restriction to the
image of any set. `mapFace` is the order isomorphism given by direct image,
which reflects inclusion by injectivity. Its value on closed sets and open
regions is given by `mapFace_val` and `mapFace_region`. Its preservation of
dimension (`mapFace_dim`) follows from `AffineMap.map_vectorSpan` and
`LinearEquiv.finrank_map_eq` applied to the linear part, including for faces
lying in proper affine subspaces.

## Subdivisions

Given $h : L \to K$ in the sense of `Refines`, `Refines.map` transports the
refinement. The region inclusion characterizing the carrier gives
`Refines.carrier_map`, namely $c_{e(h)}(e(C)) = e(c_h(C))$. Reindexing the
signed sum using `mapFace` gives `Refines.sum_map` over each corresponding
pair of faces and `Refines.balanced_map_iff` for the entire relative Euler
identity. Independently, if $F=\{x\}$, `Refines.point_of_carrier` identifies
every closed cell over $F$ with $\{x\}$ by nonemptiness and containment.
Surjectivity supplies that unique cell. Its vector span is zero
(`Face.dim_point`), so `Refines.sum_point` gives the integer sum $1$.

`mapForms` sends each cutting form $f$ to $f\circ e^{-1}$. Its values at
transported points are unchanged, so `sameSigns_map` identifies the sign
relations. Transporting the equality of regions defining `ByCuts` pointwise
now gives `Refines.byCuts_map_iff` for any finite family, including constant
forms and the empty family.
