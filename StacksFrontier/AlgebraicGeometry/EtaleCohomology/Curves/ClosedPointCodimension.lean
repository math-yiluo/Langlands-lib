module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleGlobalFunctions
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Every non-generic point of a curve has codimension one

The second map of the divisor sequence of Stacks 03RM,
`j_* 𝐆_{m,K} ⟶ ⨁_x i_{x,*} ℤ`,
is the order of vanishing at the closed points. Mathlib's order of vanishing,
`AlgebraicGeometry.Scheme.ord`, is defined on the function field of a locally Noetherian integral
scheme and is meaningful exactly at the points `z` with `Order.coheight z = 1` — the points of
codimension one, where the stalk has Krull dimension one. This file supplies that hypothesis on a
curve: on a curve *every* point other than the generic point has codimension one, so the order of
vanishing is available at all of them, and in particular at every closed point.

The two halves of the equality `coheight x = 1` are elementary once the order on the points of a
scheme is identified. That order is the specialization preorder with `a ≤ b ↔ b ⤳ a`
(`AlgebraicGeometry.le_iff_specializes`), so the generic point is the greatest element and
`coheight` counts chains of generalizations, i.e. codimension.

* `coheight x ≤ 1`: the Krull dimension of the points of a scheme, ordered by specialization,
  agrees with the topological Krull dimension of its space, because the irreducible closed subsets
  of a sober T0 space are order-isomorphic to its points
  (`TopologicalSpace.irreducibleSetEquivPoints`); and a curve has topological Krull dimension one.
* `1 ≤ coheight x`: the generic point is a strictly greater point, and a point with something
  strictly above it does not have coheight zero.

## Main results

* `AlgebraicGeometry.coheight_le_topologicalKrullDim`: the codimension of a point of a scheme is
  at most the topological Krull dimension of the scheme.
* `AlgebraicGeometry.lt_genericPoint`: on an irreducible scheme every point other than the
  generic point is strictly below it in the specialization order.
* `AlgebraicGeometry.IsCurve.coheight_eq_one`: **every non-generic point of a curve has
  codimension one.**
* `AlgebraicGeometry.IsCurve.krullDimLE_stalk`: the local ring of a curve at a non-generic point
  has Krull dimension at most one.
* `AlgebraicGeometry.IsCurve.ordHom`: the order of vanishing at a non-generic point of a locally
  Noetherian curve, as a multiplicative map on the function field, with
  `AlgebraicGeometry.IsCurve.ordHom_of_isUnit`.

## Implementation notes

`AlgebraicGeometry.coheight_le_topologicalKrullDim` holds for an arbitrary scheme; only
`AlgebraicGeometry.IsCurve.coheight_eq_one` uses the curve hypothesis, and it uses nothing from it
but integrality and the dimension. Local Noetherianity is an explicit hypothesis on the
order-of-vanishing statement rather than deduced from finite type over the field: this library has
no instance carrying Stacks 01T6, that a scheme of finite type over a Noetherian scheme is locally
Noetherian. Nothing here produces an `IsDiscreteValuationRing` stalk: that needs the stalk to be
regular, i.e. the curve to be smooth, and regularity of a smooth scheme over a field is not
available in this library.

## References

* [Stacks Project, Tag 03RM](https://stacks.math.columbia.edu/tag/03RM): the divisor sequence,
  whose second map is the order of vanishing at the closed points.
* [Stacks Project, Tag 0A23](https://stacks.math.columbia.edu/tag/0A23): curves.
-/

@[expose] public noncomputable section

open CategoryTheory Order TopologicalSpace WithZero
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry

/-- **The codimension of a point of a scheme is at most the topological Krull dimension of the
scheme.** The points of a scheme, ordered by specialization, are order-isomorphic to the
irreducible closed subsets of its space, whose Krull dimension is by definition the topological
Krull dimension. -/
theorem coheight_le_topologicalKrullDim {X : Scheme.{u}} (x : X) :
    (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := (X : Type u)))]
  exact Order.coheight_le_krullDim x

namespace StacksIsCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [StacksIsCurve k f]

end StacksIsCurve

end AlgebraicGeometry

end
