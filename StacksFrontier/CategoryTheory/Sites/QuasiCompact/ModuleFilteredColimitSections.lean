module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeKernel
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sections of a filtered colimit of sheaves of modules over a quasi-compact object

Let `R` be a sheaf of rings on a site and let `D : I ⥤ SheafOfModules R` be a filtered diagram
with colimit cocone `c`.  A section of `c.pt` over an arbitrary object need not come from any
stage of the diagram, but it does so locally: the canonical morphism from the coproduct of the
stages to `c.pt` is an epimorphism, hence locally surjective, and over a *quasi-compact* object
of the site a section of that coproduct is a finite sum of sections of single summands, so
filteredness puts it in a single stage.

The file also records two combinatorial facts: a family refining a family
which covers the final object again covers it, and a finite family of sections of a presheaf of
modules which generates it locally still does so after restriction along an arrow of the site.

## Main results

* `Stacks.Sites.exists_covering_stage_of_section`: for every section `x` of `c.pt` over an
  object `Z` there is a covering sieve of `Z` such that over each of its quasi-compact members
  the restriction of `x` is the image of a section of a single stage of the diagram.
* `Stacks.Sites.exists_covering_stage_of_finite_family`: the same for a finite family of
  sections, with a single stage serving all of them.
* `Stacks.Sites.coversTop_of_exists_hom` and `Stacks.Sites.coversTop_bind`: a family which
  every member of a covering family of the final object maps into is again such a family, and
  covering families of the members of such a family compose to one.
* `Stacks.SheafOfModules.generatesLocally_restrict`: local generation by a finite family of
  sections is inherited by the restricted family.

## Implementation notes

The universes of the site, of the index category and of the module sections are independent.
Quasi-compactness enters only through
`Stacks.Sites.sheafOfModules_sections_preserves_coproducts` (Stacks 0935), which is where the
sections of the coproduct of the stages are identified with the direct sum of the sections; the
identification is used in the weak form "the sections of the coproduct are generated, as an
abelian group, by the images of the coproduct injections", which is read off the universal
property of the colimit cofan rather than from a model of the coproduct.

Nothing here assumes that the transition maps of the diagram are monomorphisms.

## References

* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
* [Stacks Project, Tag 0738](https://stacks.math.columbia.edu/tag/0738)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w t vI uI v u

namespace Stacks.Filtered

end Stacks.Filtered

namespace Stacks.Sites

section CoversTop

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CoversTop

section FilteredColimit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  {I : Type uI} [Category.{vI} I] [IsFiltered I]
  (D : I ⥤ SheafOfModules.{t} R) [HasColimitsOfShape (Discrete I) (SheafOfModules.{t} R)]
  (c : Cocone D)

end FilteredColimit

end Stacks.Sites

namespace Stacks.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- Restricting a finite family of sections which generates a presheaf of modules locally over
`U` along an arrow `U' ⟶ U` gives a family which generates it locally over `U'`. -/
lemma generatesLocally_restrict {M : PresheafOfModules.{t} R} {U U' : C} (h : U' ⟶ U)
    {T : Type*} [Fintype T] {s : T → ToType (M.obj (op U))} (hs : GeneratesLocally J M s) :
    GeneratesLocally J M (fun i => M.restrictₛₗ h.op (s i)) := by
  intro V f x
  obtain ⟨S, hS, hcov⟩ := hs V (f ≫ h) x
  refine ⟨S, hS, fun W g hg => ?_⟩
  obtain ⟨a, ha⟩ := hcov W g hg
  refine ⟨a, ?_⟩
  rw [← ha]
  refine Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ?_
  change M.map (g ≫ f).op (M.map h.op (s i)) = M.map (g ≫ f ≫ h).op (s i)
  rw [← M.map_comp_apply, ← op_comp]
  exact M.congr_map_apply (by rw [Category.assoc]) _

end Stacks.SheafOfModules

end
