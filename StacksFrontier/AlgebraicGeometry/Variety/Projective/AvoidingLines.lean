module

public import Mathlib.Algebra.MvPolynomial.Funext
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
public import Mathlib.RingTheory.Nullstellensatz
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinates
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.Topology
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.Topology.Dimension.Codimension
public import StacksFrontier.Topology.Dimension.SpecializingSurjection
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Lines through a point avoiding a closed subvariety of codimension two

Let `V` be a nonzero finite-dimensional vector space over an algebraically closed field `k`, let
`B ⊆ 𝐏(V)` be an irreducible closed subset of codimension at least two and let `p` be a closed
point of `𝐏(V)` outside `B`. Projecting away from `p` carries `B` to a closed subset
`r_p(B) ⊆ 𝐏(W_p)` of dimension at most `dim B ≤ dim 𝐏(V) - 2 < dim 𝐏(W_p)`, so `r_p(B)` is a
proper closed subset. A closed point of its complement is a corank-one subspace of `W_p`, that
is a line through `p`, and that line misses `B`.

## Main results

* `Stacks.AlgebraicGeometry.ProjTwistChain.mapHom_toSpecZero` and
  `AlgebraicGeometry.ProjectiveSpaceOfModule.projection_comp_toSpec`: the linear projection is a
  morphism of schemes over the ground field.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.isProper_projectiveSpaceOfModuleToSpec`: the
  projective space of a nonzero finite-dimensional vector space is proper over the ground field.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.projectionDomain`: the domain of definition of the
  linear projection away from the linear subspace cut out by a submodule.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.gradedZeroRingHom_comp_algebraMap`: the inclusion of
  a submodule induces a `k`-algebra homomorphism of symmetric algebras.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.isClosed_image_projection`: a closed subset disjoint
  from that linear subspace has closed image under the projection.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.exists_line_disjoint_of_codimension_ge_two`: a
  projective line through `p` disjoint from `B`.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.exists_isOpen_subset_union_lines_disjoint`: a
  nonempty open subset of `𝐏(V)` whose closed points all lie on such a line.
* `AlgebraicGeometry.ProjectiveSpaceOfModule.exists_line_disjoint_and_isOpen_sweep`: both
  statements of the tag at once, with the open subset pinned down as the one whose closed points
  other than `p` are exactly those swept out by the avoiding lines through `p`.

## References

* [Stacks Project, Tag 0B2T](https://stacks.math.columbia.edu/tag/0B2T)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 0CYQ](https://stacks.math.columbia.edu/tag/0CYQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
open Stacks.AlgebraicGeometry.ProjShared

namespace Stacks.AlgebraicGeometry.ProjTwistChain

universe u

variable {A B σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

end Stacks.AlgebraicGeometry.ProjTwistChain

namespace AlgebraicGeometry.ProjectiveSpaceOfModule

open Stacks.AlgebraicGeometry.ProjTwistChain

universe u

variable (k V : Type u) [Field k] [AddCommGroup V] [Module k V]

/-- **The projective space of a nonzero finite-dimensional vector space is proper over the
ground field**, being isomorphic over `Spec k` to projective `n`-space. -/
public instance isProper_projectiveSpaceOfModuleToSpec [FiniteDimensional k V] [Nontrivial V] :
    IsProper (projectiveSpaceOfModuleToSpec k V) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Module.finrank_pos (R := k) (M := V)).ne'
  let e := (Over.forget (Spec (CommRingCat.of k))).mapIso
    (basisProjectiveSpaceOfModuleIso (Module.finBasisOfFinrankEq k V hn))
  have hw : e.hom ≫ (projectiveSpaceOverRing n (CommRingCat.of k) ↘ Spec (CommRingCat.of k)) =
      projectiveSpaceOfModuleToSpec k V := Over.w _
  have hP : IsProper (projectiveSpaceOverRing n (CommRingCat.of k) ↘
    Spec (CommRingCat.of k)) := inferInstance
  rw [← hw]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) e.hom _).2 hP

end AlgebraicGeometry.ProjectiveSpaceOfModule

end
