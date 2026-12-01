# The common norm-one adelic group outside the division places

For a group scheme `G` over a number field and two finite places `p₁`, `p₂`, the
away group `awayTwoFinitePlaces` consists of the adelic points with trivial
components at the two places, and `normOneAwayTwoFinitePlaces` is its norm-one
part. A `CanonicalNormOneProjection` gives the continuous retraction
`normOneAwayProjection` of the away group onto its norm-one part, with kernel
the canonical positive subgroup.

## Generic construction

Let `e` be a topological group isomorphism between the away groups of two group
schemes `H` and `G` such that `e x` lies in the canonical positive subgroup of
`G` exactly when `x` lies in that of `H`.

- `normOneAwayProjection_eq_one_iff_of_canonical`: `e` carries the kernel of
  the norm-one projection of `H` onto the kernel of that of `G`. This is
  `normOneAwayProjection_ker` on both sides.
- `normOneAwayEquivOfCanonical`: the induced topological group isomorphism of
  the norm-one away groups, built by `continuousMulEquivOfSplitProjections`
  from the two retractions and the two inclusions. By
  `normOneAwayEquivOfCanonical_apply` it is inclusion, then `e`, then
  projection.
- `normOneAwayEquivOfCanonical_projection` and
  `normOneAwayEquivOfCanonical_symm_projection`: the induced isomorphism and
  its inverse commute with the norm-one projections. For a point `x` of the
  away group of `H`, the quotient of the included projection of `x` by `x`
  lies in the kernel of the projection, so its image under `e` lies in the
  kernel on the other side.

## The division algebra and `GL_n`

For charts `C : DivisionAlgebraAwayCharts A n p₁ p₂` of an algebra `A` whose
nonzero elements are units, `awayHomeomorph_mem_canonicalSubgroup_iff` supplies
the hypothesis on `C.awayHomeomorph`. The specialization is

- `DivisionAlgebraAwayCharts.normOneAwayHomeomorph`, the isomorphism from the
  norm-one away group of the unit group of `A` to that of `GL_n`;
- `normOneAwayHomeomorph_projection` and
  `normOneAwayHomeomorph_symm_projection`, its compatibility with the norm-one
  projections of the two full away groups.

These identify the groups over which the factors away from the two division
places of matching orbital integrals are computed.
