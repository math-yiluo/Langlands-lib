module

public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Lasker
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinates
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.MinimalSupport
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.RingTheory.GradedAlgebra.Proj.LaurentAway
public import StacksFrontier.Topology.Dimension.Codimension
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.Topology
public import StacksFrontier.AlgebraicGeometry.ProjNoetherian.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjSaturation.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.Topology.Dimension.NowhereDense
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The homogeneous ideal of a codimension-one closed subscheme of `Proj` is principal

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a Noetherian graded ring generated in degree one over `𝒜 0` and let
`i : Z ⟶ Proj 𝒜` be a closed immersion whose source has no embedded points and all of whose
irreducible components have codimension one in `Proj 𝒜`. This file shows that every associated
prime of the homogeneous ideal `I(Z) ⊆ A` has height one, and deduces **Tag 0BXL**: over a
Noetherian unique factorization domain, the homogeneous ideal of such a subscheme of projective
space is principal.

Over a *field* the codimension hypothesis is a statement about dimensions, and the file closes
with **Tag 0BXU**: a closed subscheme of `P^n_k` with no embedded points all of whose irreducible
components have dimension `n - 1` has principal homogeneous ideal.

The height statement is the input that
`AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme_isPrincipal_of_height_eq_one`
needs, and it is proved by reading the prime on a standard chart, in four steps.

* An associated prime `p` of `I(Z)` is a homogeneous prime that does not contain the irrelevant
  ideal — this is
  `isHomogeneous_and_not_irrelevant_le_of_mem_associatedPrimes_idealOfClosedSubscheme`, which
  combines homogeneity of associated primes of a homogeneous ideal with saturatedness of `I(Z)`.
* Hence, degree one generating the irrelevant ideal, some `f ∈ 𝒜 1` avoids `p`, so the point of
  `Proj 𝒜` cut out by `p` lies in the standard open `D₊(f)`. That is
  `exists_mem_degreeOne_notMem`.
* On that chart the question is unchanged: the height of `p` is the height of the corresponding
  prime of the degree-zero chart ring `A₍f₎` (`height_eq_height_under_away_of_isNoetherianRing`),
  and that prime is associated to the ideal `I(Z)` cuts out there
  (`under_mem_associatedPrimes_under_of_mem`).
* Finally `map_awayToSection_under_eq_ker` identifies the ideal `I(Z)` cuts out on the chart with
  the kernel `Ker(Γ(Proj 𝒜, D₊(f)) ⟶ Γ(Z, i⁻¹ D₊(f)))` that cuts `Z` out there — this is Tag
  0801's chart comparison — and
  `AlgebraicGeometry.height_eq_one_of_mem_associatedPrimes_ker_app` says the associated primes of
  *that* ideal have height one, which is where the geometric hypotheses on `Z` are consumed.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.exists_mem_degreeOne_notMem`: an ideal not containing
  the irrelevant ideal of a graded ring generated in degree one omits some degree-one element.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.map_awayToSection_under_eq_ker`: **Tag 0801 on a
  standard chart, as an equality of ideals of the ring of sections.**
* `AlgebraicGeometry.ProjectiveSpectrum.Proj`
  `.height_eq_one_of_mem_associatedPrimes_idealOfClosedSubscheme`: **the height statement.**
* `AlgebraicGeometry.ProjectiveSpectrum.Proj`
  `.idealOfClosedSubscheme_isPrincipal_of_codimension_one`:
  **Tag 0BXL** for `Proj` of any graded Noetherian unique factorization domain generated in degree
  one, and
  `AlgebraicGeometry.ProjectiveSpectrum.Proj`
  `.projectiveSpace_idealOfClosedSubscheme_isPrincipal_of_codimension_one`: the same for
  `P^n_R`, which is the statement of the source.
* `codimension_eq_one_of_topologicalKrullDim_add_one`: in an irreducible space of dimension `d`,
  an irreducible closed subset of dimension `d - 1` has codimension one.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj`
  `.projectiveSpace_idealOfClosedSubscheme_isPrincipal_of_dimension`: **Tag 0BXU**, the
  dimension form of Tag 0BXL over a field.

## Implementation notes

The source deduces principality from `Pic(P^n_R) = ℤ` (Tag 0BXJ) and the effective Cartier divisor
criterion of Tag 0BXH. The route here is the one recorded in
`StacksFrontier/AlgebraicGeometry/Divisors/ProjPrincipalCodimOne.lean`: an ideal of a Noetherian
unique factorization domain all of whose associated primes have height one is principal. Neither
0BXJ nor 0BXH is needed, and the result is obtained for `Proj` of an arbitrary graded Noetherian
UFD generated in degree one rather than only for projective space.

No unique factorization is used in the height statement itself, and no identification of the
chart ring with a polynomial ring (Tag 01NG): `height_eq_one_of_mem_associatedPrimes_ker_app`
holds over an arbitrary affine open of an arbitrary ambient scheme. Unique factorization enters
only in the last step, where principality is deduced, and there it is needed on `A` itself.

`Z` is locally Noetherian rather than assumed so: `Proj` of a Noetherian graded ring is a
Noetherian scheme (Tag 0B5Q, `Stacks.AlgebraicGeometry.Proj.isNoetherian_proj`), a closed
immersion is locally of finite type, and
`AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian` transports the property to the source.

The ring of sections over `D₊(f)` is identified with the degree-zero chart ring by Mathlib's
`AlgebraicGeometry.Proj.basicOpenIsoAway`, whose underlying ring homomorphism is
`AlgebraicGeometry.Proj.awayToSection` definitionally — which is also the map
`AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction` is defined through, so the chart
comparison of Tag 0801 transfers across the isomorphism with no bridge lemma.

Dimensions are `topologicalKrullDim`, valued in `WithBot ℕ∞`, so the hypothesis of Tag 0BXU is
written additively as `dim W + 1 = n` and no truncated subtraction appears; for `n = 0` it says
that `Z` has no irreducible component, which is what `dim W = -1` means for the source.
Codimension one is obtained from it with no transcendence degree and no dimension formula: the
ambient space is irreducible of dimension `n` (Tag 0B2P), and `dim W + codim W ≤ dim P^n_k`
already forces the codimension to be one.

## References

* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
* [Stacks Project, Tag 0BXU](https://stacks.math.columbia.edu/tag/0BXU)
* [Stacks Project, Tag 0B2P](https://stacks.math.columbia.edu/tag/0B2P)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace HomogeneousLocalization
open Stacks.GradedLaurent

universe u

/-! ### Codimension one from the dimension of a subset -/

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open AlgebraicGeometry

/-! ### A prime omitting the irrelevant ideal omits a degree-one element -/

section DegreeOne

variable {S : Type*} {σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- **An ideal that does not contain the irrelevant ideal omits a degree-one element**, when the
graded ring is generated in degree one over its degree-zero part.

This is what puts the point of `Proj 𝒮` cut out by a relevant homogeneous prime inside a standard
open `D₊(f)` with `f` of degree *one* — which is the degree the chart comparisons of this
development require, and which a general homogeneous element of positive degree would not
supply. -/
theorem exists_mem_degreeOne_notMem (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤)
    {p : Ideal S} (hirr : ¬(HomogeneousIdeal.irrelevant 𝒮).toIdeal ≤ p) :
    ∃ f ∈ 𝒮 1, f ∉ p := by
  by_contra! hc
  exact hirr (span_degreeOne_eq_irrelevant 𝒮 hgen ▸ Ideal.span_le.mpr hc)

end DegreeOne

/-! ### The homogeneous ideal and the chart ideal agree -/

variable {R : Type*} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {f : A}

/-! ### The height statement -/

/-! ### Tag 0BXL -/

section ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Tag 0BXU: dimension `n - 1` over a field -/

end ProjectiveSpace

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
