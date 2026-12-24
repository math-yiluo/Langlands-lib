# Finite polytopal complexes and their carrier maps

Import `Langlands.Topology.Polyhedral.Basic`. All names below are relative to
`Langlands.Topology.Polyhedral`. This is an internal geometric interface derived
from Mathlib's `intrinsicInterior`, `IsExtreme` and finite-dimensional convexity
results. The ambient affine space is written in coordinates after a choice of
origin, as any finite-dimensional real normed vector space `V`. The cells may
have any affine dimension, including zero. The empty complex is allowed.

## Closed and open faces

`Complex V` consists of a finite set of nonempty compact convex subsets of `V`.
The intersection of any two must be extreme in each, in the sense that a point
of the intersection strictly between two points of the first cell forces both
endpoints into the intersection. Each point of each cell must belong to the
relative interior of some cell. These conditions suffice for the usual geometric
face and polytope properties, as follows.

* `extend_ray` and `extend_segment` continue a segment a little past a point of
  the relative interior by continuity in the affine span. Hence an extreme subset
  containing such a point contains the whole cell (`extreme_full`). In particular
  if the relative interior of `F` meets `G`, the whole closed `F` lies in `G`
  (`Complex.Face.le_of_mem`). Two open faces meeting at a point coincide.
* `Complex.mem_of_extreme` applies this argument in both directions to a
  nonempty convex extreme subset of a cell and to the open face containing a
  relative interior point of that subset. This recovers every nonempty face,
  including any nonempty intersection of cells. In particular each extreme point
  is a singleton cell, so the extreme points are finite (`Face.vertices_finite`
  inside `Complex`). `Face.hull_vertices` uses
  `closure_convexHull_extremePoints` and closedness of the convex hull of a
  finite set. Thus every cell is a convex polytope.
* `K.Face` is the subtype of closed cells ordered by inclusion. For `F : K.Face`,
  `F.val` is the closed cell, `F.region` its relative interior and `F.dim` the
  real dimension of its direction space `vectorSpan ℝ F.val`. The open-segment
  lemma for convex relative interiors proves convexity of the region and its
  density in the closed cell (`region_convex`, `closure_region_eq`). Hence
  `Face.le_iff` identifies the order with containment in the closure of the
  open coface. `Complex.mem_support` expresses the support as the union of the
  open faces.

## Subdivisions

`Refines L K` says that the supports agree and each open face of `L` is
contained in an open face of `K`. `Refines.carrier` chooses this uniquely
determined face (`carrier_eq`). Closure is monotone, so a point of a new face
lying below another belongs to the closure of the latter's carrier. The
incidence criterion gives monotonicity. Coverage gives `carrier_surjective`.
Uniqueness proves `carrier_refl` and `carrier_trans`, with the finer complex
first in `Refines.trans`.

`carrier_le` says that the carrier lies below `F` exactly when the new closed
cell is contained in `F.val`. `Complex.restrict` keeps the cells contained in a
set. For an old closed face this has support exactly that face on both sides
of the subdivision (`Complex.support_restrict`). `Refines.restrict` gives the
resulting subdivision and `carrier_restrict` commutes with the two inclusion
order embeddings. This formulation also applies inside a single finite closed
face chart of a locally finite complex.
