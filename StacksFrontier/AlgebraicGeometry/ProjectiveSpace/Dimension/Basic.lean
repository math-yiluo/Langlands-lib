module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import StacksFrontier.RingTheory.GradedAlgebra.SymmetricAway.DegreeOneChart
public import StacksFrontier.Topology.Dimension.Equidimensional
public import StacksFrontier.Topology.Dimension.LocalKrullDim

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The dimension of projective space

Projective space `ℙ^{r-1}` over a field `K` is `Proj` of the polynomial algebra on `r` variables,
graded by total degree. It is covered by the `r` standard affine charts `D₊(Xᵢ)`, and each chart
is the spectrum of a polynomial algebra on `r - 1` variables over `K`
(`Stacks.SymmetricAway.chartAlgEquiv`), hence has dimension `r - 1`. Two facts follow.

The topological Krull dimension of `ℙ^{r-1}` is `r - 1`. The lower bound is that a chart is a
subspace. The upper bound is local: the dimension of a space is the supremum of its local
dimensions (`TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim`), and the local dimension
at a point is bounded by the dimension of any open neighbourhood of it, so by the dimension of
whichever chart contains the point.

`ℙ^{r-1}` is equidimensional. Each chart is irreducible, being the spectrum of a polynomial
algebra over a field; an irreducible component of the whole space which meets a chart therefore
restricts to the chart's unique irreducible component, namely the whole chart, and so contains
that chart. A component thus has dimension at least `r - 1`, and at most the dimension of the
whole space, which is `r - 1`.

Together these are what `AlgebraicGeometry.RelativeDimension` asks of a nonempty fibre, and so
they are the input to the relative dimension of a projective bundle: the fibres of a projective
bundle of rank `r` are the projective spaces `ℙ^{r-1}` over the residue fields of the base.

## Main results

* `Stacks.ProjectiveSpace.topologicalKrullDim_basicOpen`: a standard chart of projective space
  has dimension one less than the number of variables.
* `Stacks.ProjectiveSpace.topologicalKrullDim_proj`: so does projective space itself.
* `Stacks.ProjectiveSpace.irreducibleSpace_basicOpen`: each standard chart is irreducible.
* `Stacks.ProjectiveSpace.basicOpen_subset_of_mem_irreducibleComponents`: an irreducible
  component contains every standard chart it meets.
* `Stacks.ProjectiveSpace.equidimensional_proj`: projective space over a field is
  equidimensional.
* `Stacks.ProjectiveSpace.equidimensional_and_topologicalKrullDim_proj_fin`: the two statements
  together, for the variables indexed by `Fin r`.

## Implementation notes

The index type of the variables is an arbitrary finite type `σ`, and the dimension is
`Nat.card σ - 1`; `Fin r` versions of the two main results are derived at the end, because that
is the form in which a projective bundle of rank `r` presents its fibres. Nonemptiness of `σ` is
needed for the dimension — for `σ` empty `Proj K` is the empty scheme, whose dimension is `⊥` and
not `0` — but not for equidimensionality, which is vacuous there.

The charts are handled as *subspaces* of `Proj`, i.e. through the coercion of
`AlgebraicGeometry.Proj.basicOpen` to a `Set`, rather than as the open subschemes
`Scheme.Opens.toScheme`: the two carriers agree, and the subspace form is the one that
`topologicalKrullDim_subspace_le` and `preimage_mem_irreducibleComponents` expect.

Only `iSup_basicOpen_X_eq_top` carries a `@[stacks]` attribute, for the covering half of tag
01NG, which it proves for an arbitrary coefficient ring and index type; the affine-space half of
that tag is `AlgebraicGeometry.ProjectiveSpace.basicOpenXIsoAffineSpace`. Nothing else here is one
of the assertions of a Stacks tag. The relative dimension of a projective bundle is part of tag
02TX, whose statement is about the relative `Proj` of a symmetric algebra; this is one input to it.

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
* [Stacks Project, Tag 0058](https://stacks.math.columbia.edu/tag/0058)
-/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial TopologicalSpace Stacks.SymmetricAway

namespace Stacks.ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

/-! ### The standard covering -/

section Covering

variable {R : Type u} [CommRing R] {σ : Type v}

/-- **The standard opens `D₊(Xᵢ)` cover `Proj` of the polynomial algebra graded by total
degree.** For `R = ℤ` and `σ = Fin (n + 1)` this is the standard covering of projective
`n`-space over the integers. -/
@[stacks 01NG "standard-open covering"]
theorem iSup_basicOpen_X_eq_top (R : Type u) [CommRing R] (σ : Type v) :
    (⨆ i : σ, Proj.basicOpen (homogeneousSubmodule σ R) (X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ X (fun i => ⟨1, X_mem_homogeneousSubmodule_one i⟩)
    (adjoin_range_X_gradeZero R σ)

end Covering

variable {K : Type u} [Field K] {σ : Type v} [Finite σ]

/-! ### The standard charts -/

/-! ### The dimension -/

/-! ### Equidimensionality -/

/-! ### Projective space on `Fin r` variables -/

end Stacks.ProjectiveSpace

end
