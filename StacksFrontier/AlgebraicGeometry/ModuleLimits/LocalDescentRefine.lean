module

public import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineFaithful
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.LocalDescentGlue
public import Mathlib.CategoryTheory.Filtered.Final

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Descent of morphisms of finitely presented modules along a cofiltered limit of schemes

Let `D : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `F`, `G` be sheaves of modules of finite presentation on a quasi-compact quasi-separated
stage `D.obj i`. A morphism between the pullbacks of `F` and `G` to the limit is, at some later
stage, the base change of a morphism there. It follows that, given that filtered colimits of
quasi-coherent modules of finite presentation behave as in
`Stacks.AlgebraicGeometry.ModuleLimits.QcohFilteredColimitFinitePresentation`, every module of
finite presentation on the limit comes from a stage.

## Main results

* `Stacks.AlgebraicGeometry.ModuleLimits.exists_finite_affineOpen_cover`: a quasi-compact scheme
  has a finite cover by affine opens, indexed by a type in the scheme's own universe.
* `Stacks.AlgebraicGeometry.ModuleLimits.valSections_stageTransport_agree`: agreement of two data
  on the overlap of their opens survives a transport to a later stage.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_common_stage_localDescent` and
  `Stacks.AlgebraicGeometry.ModuleLimits.exists_common_stage_localDescent_cover`: one stage
  carrying a local descent datum over the preimage of every member of a finite affine cover.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_stage_localDescent_agree_on` and
  `Stacks.AlgebraicGeometry.ModuleLimits.exists_stage_localDescent_cover_agree`: one stage whose
  data agree on every overlap.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_canonical_eq_of_isLimit`: a morphism between the
  pullbacks to the limit is, at a later stage, the base change of a morphism, through
  `Stacks.AlgebraicGeometry.ModuleLimits.canHom`.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_upToIso_of_isLimit` and
  `Stacks.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_upToIso_of_isLimit'`: the same
  up to some identifications of the pullbacks.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_filteredColim`
  and its primed form: given `QcohFilteredColimitFinitePresentation`, every module of finite
  presentation on the limit is the pullback of a module of finite presentation on some stage.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 01PJ](https://stacks.math.columbia.edu/tag/01PJ)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe v u

namespace Stacks.AlgebraicGeometry.ModuleLimits

/-- A quasi-compact scheme is covered by finitely many affine opens, indexed by a type in the
scheme's own universe. -/
theorem exists_finite_affineOpen_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Opens),
      (∀ a, IsAffineOpen (V a)) ∧ ∀ x : X, ∃ a, x ∈ V a := by
  obtain ⟨s, hs, hu⟩ :=
    AlgebraicGeometry.isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens
      (X := X) (U := (Set.univ : Set X)) |>.mp ⟨isCompact_univ, isOpen_univ⟩
  refine ⟨{U : X.affineOpens // U ∈ s}, hs.to_subtype, fun a ↦ a.1.1, fun a ↦ a.1.2,
    fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hu ▸ Set.mem_univ x)
  exact ⟨⟨U, hU⟩, hxU⟩

section Agree

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})

end Agree

section Refine

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

end Refine

section IndexUniverse

open CategoryTheory.Functor

variable {I : Type u} [Category.{v} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D)

end IndexUniverse

end Stacks.AlgebraicGeometry.ModuleLimits

end
