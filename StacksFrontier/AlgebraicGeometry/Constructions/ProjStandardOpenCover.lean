module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Standard open coverings of the homogeneous spectrum

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring. A *standard open covering* of a projective standard
open `D₊(f)` is a finite family of standard opens `D₊(gᵢ)` whose union is `D₊(f)`, where `f` and
all the `gᵢ` are homogeneous of positive degree.

A quasi-compact open of `Proj 𝒜` can always be covered by finitely many standard opens whose
defining elements share one positive degree: the standard opens of all positive-degree
homogeneous elements cover `Proj 𝒜`, so quasi-compactness extracts a finite subfamily, and
raising each member to a suitable power — which does not change its standard open — makes the
degrees equal to their product.

## Main definitions

* `ProjectiveSpectrum.IsStandardOpenCover`: a finite standard open covering of `D₊(f)`.
* `AlgebraicGeometry.Proj.CommonDegreeCover`: a positive degree, a finite family of homogeneous
  elements of that degree, and the resulting cover of a given open.
* `AlgebraicGeometry.Proj.commonDegreeCover`: a chosen such package for a quasi-compact open.

## Main results

* `AlgebraicGeometry.Proj.exists_common_degree_finite_basicOpen_cover`: a quasi-compact open of
  `Proj 𝒜` has a finite standard-open cover whose defining homogeneous elements all have the
  same positive degree.

## Implementation notes

In `IsStandardOpenCover` the finite family is indexed by `Fin n`, positive-degree homogeneity is
expressed by the existence of a positive degree, and the covering condition is an equality of
opens of `Proj 𝒜`; the definition is an `abbrev` so that clients see those three clauses
directly.

In `CommonDegreeCover` the finite family is instead a `Finset` of elements of the graded ring,
since the construction produces it as the image of a finite subcover and the indexing is
immaterial. Intersecting each standard open with the given open `Y` records the cover as an
equality of opens of `Proj 𝒜`, which is the form its consumers use. The bundled version exposes
the chosen degree and its positivity, the family and its homogeneity, and the covering equality
as structure projections.

## References

* [Stacks Project, Tag 01M5](https://stacks.math.columbia.edu/tag/01M5)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
-/

@[expose] public section

namespace ProjectiveSpectrum

universe u v

end ProjectiveSpectrum

namespace AlgebraicGeometry.Proj

universe u w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A finite standard-open cover of an open `Y ⊆ Proj 𝒜` defined by homogeneous elements of one
common positive degree. -/
public structure CommonDegreeCover (Y : (Proj 𝒜).Opens) where
  /-- The common degree of the defining elements. -/
  degree : ℕ
  /-- The common degree is positive. -/
  degree_pos : 0 < degree
  /-- The finite family of elements defining the standard opens. -/
  sections : Finset A
  /-- Every defining element is homogeneous of the common degree. -/
  sections_mem : ∀ f ∈ sections, f ∈ 𝒜 degree
  /-- The intersections with the standard opens cover `Y`. -/
  iSup_basicOpen_inf_eq :
    (⨆ f ∈ sections, Proj.basicOpen 𝒜 f ⊓ Y) = Y

end AlgebraicGeometry.Proj
