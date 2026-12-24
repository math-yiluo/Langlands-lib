# Cellular sheaves in finite polytopal charts

Import `Langlands.Topology.CellularSheaf.Polytopal`. It imports
`Langlands.Topology.CellularSheaf.Subdivision` and
`Langlands.Topology.Polyhedral.Basic`. The names below are relative to
`Langlands.Topology.CellularSheaf`, with `Polyhedral` denoting the sibling
namespace `Langlands.Topology.Polyhedral`.

## One finite complex

For a `Polyhedral.Complex V` in a finite-dimensional real normed vector
space, `polyhedralCells` uses the actual face poset `K.Face`. The regions
are the relative interiors `F.region`, connected by convexity and
nonemptiness. `F.closure_region_eq` identifies their closures with the
compact closed cells. `Polyhedral.Complex.Face.le_of_mem` gives the
frontier condition and `eq_of_mem` gives disjointness. Finiteness gives
local finiteness, and `Polyhedral.Complex.mem_support` gives coverage.
This includes zero-dimensional and lower-dimensional faces.

For `h : Polyhedral.Refines L K`, `polyhedralRefines h` uses the support
equality and containment of regions. `polyhedral_carrier` identifies its
carrier with `h.carrier` by uniqueness. Hence `polyhedral_isCarrier h`
proves finite connected fibres, coface lifting and surjectivity without
further assumptions. For example, `(polyhedral_isCarrier h).homEquiv F G`
is a linear equivalence to the space of all morphisms between the
pullbacks along `h.carrier`.

`affineIso` takes a real affine equivalence between the two coordinate
spaces and a bijection of faces carrying each closed cell to its image.
The affine equivalence is a homeomorphism and carries relative interiors
to relative interiors. Hence it gives a `Cells.Iso`, to which
`sections_square`, `compact_square` and `hom_square` apply when the same
affine equivalence identifies both subdivisions. `affine_carrier` gives
the pointwise equation on the original polytopal carriers. These arguments
require neither an orientation nor a choice of full-dimensional cells.

## Gluing across closed faces

`FaceChart p U` describes one finite subdivision of a closed old face `p`.
Its old face poset is identified with `Set.Iic p`, its fine face poset
with the induced order on `U`. The local map is the finite geometric carrier
between these two index changes. `FaceChart.isCarrier` follows by composition
with the two order isomorphisms. Each chart has its own coordinate space.

`SubdivisionAtlas P Q` uses old and fine face posets `P` and `Q`. The
patches `patch p` of fine cells in closed old faces are lower sets covering
`Q`. Compatibility says that for a fine cell in the chart at `p`, membership
in the patch at `q` is equivalent to its local carrier lying below `q`.
This describes closed-face membership on overlaps. It imposes no
connectivity or lifting requirement on the global order map.

* `carrier` chooses a chart containing each new cell. By compatibility
  `mem_patch` characterizes the result as the least old face whose patch
  contains the cell. Lower sets give monotonicity and antisymmetry gives
  `carrier_chart`, independence of the choice.
* `isCarrier` uses the chart at `p` for the fibre over `p`. Its top old
  face has a fine lift. The whole fibre lies in the finite patch, and any
  fine cell whose carrier is below `p` lies in the same patch. Thus the
  local lifting theorem lifts to the top face. The fibre there is exactly
  the global fibre over `p`, so comparison-invariant predicates are constant
  by the local theorem.
* `carrier_eq` identifies this map with the geometric carrier whenever
  the two cell structures are realized on one space and patch membership
  is containment in the corresponding closed face. `ofRefines` obtains
  such charts directly for finite subdivisions using `Polyhedral.Refines.restrict`
  and `carrier_restrict`. `ofRefines_carrier` recovers the given carrier.
* `square` proves commutation under any pair of order isomorphisms preserving
  patch membership, by the same least-face characterization. This includes
  reindexing by compatible cellular identifications of the charts.

For `A : SubdivisionAtlas P Q`, `A.isCarrier.sectionsEquiv F`,
`A.compactEquiv F` and `A.isCarrier.homEquiv F G` now give all three
comparisons. A vector or component at `x` is the old one at `A.carrier x`.
The inverse recovers the coarse value from any such `x`, by the
`IsCarrier` evaluation lemmas. The composition laws and equality transport
in `IsCarrier` apply in particular to `square`. These constructions need
no single affine embedding and allow infinitely many old cells.
The atlas alone uses finite cell support. On a locally finite realization
with compact cell closures `Cells.compact_iff` gives exactly geometric
compact support.

## Origin

This is an application of the degree-zero argument of `Subdivision` to
the polytopal face and restriction constructions in `Polyhedral.Basic`.
The source for the face and subdivision conventions is J. M. Curry,
*Sheaves, Cosheaves and Applications*, arXiv:1303.3255,
`curry-1303-3255-sheaves`, SHA-256
`82e95395b95777063dad315bcaa8501beb2b07afde8591fd736e6642927cc912`,
Definitions 4.1.1 and 4.1.5–6 (pp. 67–69), §5.1.2 (p. 83),
§7.3.2 (pp. 126–128). The chart and affine comparisons here are derived
from those conventions and the geometric properties just described.
