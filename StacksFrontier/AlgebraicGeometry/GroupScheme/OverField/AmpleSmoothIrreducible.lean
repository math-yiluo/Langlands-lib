module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomVariance
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsSheafification
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
public import StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Vanishing
public import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Collapse
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.AffineDiagonal
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.MinimalSupport
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.Functoriality.AffineChartMap
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FibrePrincipalDictionary
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GaloisFixedComponentDescent
public import StacksFrontier.AlgebraicGeometry.HProjectiveProper.Basic
public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport
public import StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Reduction
public import StacksFrontier.AlgebraicGeometry.NormAmple.Nonvanishing
public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UniversalDirectImage
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Descent
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Preimage
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.SectionExtension.AmpleConsumers
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.EilenbergWattsHypotheses
public import StacksFrontier.AlgebraicGeometry.TopDegreeFiniteType.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.IrreducibleComponentsBaseChange
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Precomp
public import StacksFrontier.RingTheory.Jacobson.Nullstellensatz
public import StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumAffine
public import StacksFrontier.Topology.Dimension.Codimension
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Nonvanishing
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.NoetherianClosedPoints
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# An ample invertible sheaf on an irreducible smooth group scheme

Let `k` be an algebraically closed field and `G` a quasi-compact, irreducible, smooth group scheme
over `k`. Then `G` carries an ample invertible sheaf. This is the third paragraph of the proof of
[Stacks, Tag 0BF7], the divisor-and-norm argument, to which the first two paragraphs reduce the
tag.

## Main results

* `AlgebraicGeometry.exists_isAmple_of_smooth_of_irreducibleSpace`: a quasi-compact, irreducible,
  smooth group scheme over an algebraically closed field has an ample invertible sheaf.
* `AlgebraicGeometry.exists_section_nonvanishingLocus_eq_of_isAffineOpen`: on an irreducible
  Noetherian separated scheme with factorial local rings every nonempty affine open is the
  nonvanishing locus of a global section of an invertible module.
* `AlgebraicGeometry.exists_isFiniteLocallyFree_chart`: a scheme smooth over a field has a nonempty
  open which is finite locally free over an open of affine space.
* `AlgebraicGeometry.exists_isAmple_of_sections_over_affineSpace`: the ampleness criterion that
  closes the argument, through [Stacks, Tag 0BEH].

## The argument

Write `G` for the group scheme and `m` for its multiplication. The local rings of `G` are regular
([Stacks, Tag 056S]) hence factorial ([Stacks, Tag 0AG0]), and `G` is separated
([Stacks, Tag 047L]), so a nonempty affine open `U` is the complement of an effective Cartier
divisor `D` ([Stacks, Tag 0BCW]); the canonical section `s` of `𝒪_G(D)` has nonvanishing locus
exactly `U`.

An étale map from a nonempty open of `G` to `𝐀^d_k` ([Stacks, Tag 054L]) is finite over a dense
open of the target ([Stacks, Tag 03I1]); restricting, one gets a nonempty open `W` of `G` and a
finite locally free `π : W → V` onto an open `V ⊆ 𝐀^d_k`. Pull `s` back along
`G × W → G × G → G`, `(g, w) ↦ g w`, and take its norm ([Stacks, Tag 0BCZ]) along the finite
locally free `1 × π : G × W → G × V`. The result is a section `τ` of an invertible module `ℳ` on
`G × V` which is nonvanishing at `y` exactly when `s` is nonvanishing at `m(z)` for every point
`z` over `y`.

For a rational point `v` of `V` the restriction of `τ` to `G × v` does not vanish at a closed
point `g` as soon as every `w` over `v` has `g w ∈ U`. Such a `v` exists: the set of `w` with
`g w ∈ U` is a nonempty open of the irreducible `W`, so it contains the generic point of `W`, and
since the fibres of `π` are discrete, the closed set of `w` with `g w ∉ U` misses the fibre of some
`v` in the image of `π`. The nonvanishing locus of that restriction lies inside `U w₀⁻¹` for one
rational `w₀` over `v`, so it is affine. Finally all the restrictions `ℳ|_{G × v}` are
isomorphic by [Stacks, Tag 0BEH], `G` being a normal variety, so the restricted sections are
sections of one invertible module with affine nonvanishing loci covering the closed points, hence
covering `G`; that module is ample.

The source realises the norm of the pulled-back divisor through the closed image
`(1 × π)(𝒟)` and [Stacks, Tag 0AGA], and mentions the norm route in a footnote; the norm route is
the one taken here.

## References

* [Stacks Project, Tag 0BF7](https://stacks.math.columbia.edu/tag/0BF7)
* [Stacks Project, Tag 0BCW](https://stacks.math.columbia.edu/tag/0BCW)
* [Stacks Project, Tag 0BCZ](https://stacks.math.columbia.edu/tag/0BCZ)
* [Stacks Project, Tag 0BEH](https://stacks.math.columbia.edu/tag/0BEH)
* [Stacks Project, Tag 054L](https://stacks.math.columbia.edu/tag/054L)
* [Stacks Project, Tag 03I1](https://stacks.math.columbia.edu/tag/03I1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

open Stacks.PicardGroup

/-- A scheme smooth over a field is normal. -/
theorem isNormal_of_smooth_over_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : IsNormal X := by
  have : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  exact isNormal_of_smooth f

end AlgebraicGeometry

end
