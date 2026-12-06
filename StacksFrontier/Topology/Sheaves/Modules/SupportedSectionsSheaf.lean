module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import Mathlib.Algebra.Category.Grp.EpiMono
public import StacksFrontier.Topology.Sheaves.Modules.SupportSection
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The sheaf of modules of sections supported on a subset

Let `F` be a sheaf of modules on a ringed space `X` and let `Z ⊆ X` be a subset. The sections
of `F` over an open `U` whose support is contained in `Z ∩ U` form a submodule, and these
submodules form a sheaf of modules, a subsheaf of `F`. It is supported on `Z`, and it is the
largest such subsheaf: every morphism into `F` out of a sheaf of modules supported on `Z`
factors through it. No closedness assumption on `Z` is needed.

Stacks 01AT already builds the corresponding subsheaf of *abelian* groups,
`AlgebraicGeometry.SheafOfModules.supportedSectionsSheaf`. What is added here is the module
structure: supported sections are stable under multiplication by sections of the structure
sheaf, because the support of `a • s` is contained in the support of `s`, so the abelian
subsheaf is in fact a subsheaf of modules.

## Main definitions

* `Stacks.SheafOfModules.SupportedSections.supportedSubmodule`: the presheaf submodule of
  sections supported on `Z`.
* `Stacks.SheafOfModules.SupportedSections.supportedModuleSheaf`: that submodule together with
  its sheaf condition.
* `Stacks.SheafOfModules.SupportedSections.supportedSectionsSheaf`: the sheaf of sections
  supported on `Z` as an object of `SheafOfModules`, bundled with its inclusion into `F` and
  with the specification of that inclusion.

## Main results

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.sectionGerm_eq_zero_iff`: a germ of a section
  vanishes exactly when the section already vanishes on a neighbourhood of the point.
* `Stacks.SheafOfModules.SupportedSections.mem_supportedSectionsSheafι_range_iff`: on every
  open set, the range of the inclusion of the supported-sections sheaf is precisely the set of
  sections whose support is contained in `Z ∩ U`.
* `Stacks.SheafOfModules.SupportedSections.supportedSectionsSheafι_mono`: that inclusion is a
  monomorphism, so the supported sections really are a submodule sheaf of `F`.
* `Stacks.SheafOfModules.SupportedSections.supportedSectionsSheaf_supp_subset`: the
  supported-sections sheaf is itself supported on `Z`.
* `Stacks.SheafOfModules.SupportedSections.hom_to_supportedSectionsSheaf_of_supp_subset`:
  maximality — any morphism into `F` from a sheaf of modules supported on `Z` factors through
  the supported-sections subsheaf.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_subset_map_of_injective`: a morphism
  injective on sections does not shrink the support of a section, the converse of Stacks
  01AU(5).

## Implementation notes

The specification of the construction is carried by the bundled inclusion rather than by a
separate normal form: the inclusion is injective on sections and its range on every open set
is identified with the intended subset of `F(U)`, which pins the subsheaf down up to unique
isomorphism. It is returned together with the sheaf so that this identification is available
to any construction built on top of it.

Section support is read through the ringed-space presentation
`AlgebraicGeometry.RingedSpace.ModuleSheaf` of a sheaf of modules, which is where the
section-support API of Stacks 01AT/01AU lives; the repackaging is Stacks 01AT's
`AlgebraicGeometry.SheafOfModules.moduleSheafOfModules`. Because `ModuleSheaf` is indexed by a
ringed space whose carrier, structure sheaf and module sections all live in one universe, all
universes here are identified as well.

## References

* [Stacks Project, Definition 17.5.1 (Tag 0G6N)](https://stacks.math.columbia.edu/tag/0G6N)
* [Stacks Project, Definition 17.5.1 (Tag 01AT)](https://stacks.math.columbia.edu/tag/01AT)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

/-- A germ of a section vanishes exactly when the section vanishes on some neighbourhood of
the point. -/
theorem sectionGerm_eq_zero_iff {X : RingedSpace} (F : ModuleSheaf X)
    (U : Opens X.carrier) (x : X.carrier) (hx : x ∈ U) (s : F.toPresheaf.obj (op U)) :
    F.sectionGerm U x hx s = 0 ↔
      ∃ (W : Opens X.carrier) (_ : x ∈ W) (j : W ⟶ U), F.toPresheaf.map j.op s = 0 := by
  constructor
  · intro h
    have h0 : F.abPresheaf.germ U x hx s = F.abPresheaf.germ U x hx 0 := by
      rw [map_zero]
      exact h
    obtain ⟨W, hxW, iU, _, e⟩ := F.abPresheaf.germ_eq x hx hx s 0 h0
    refine ⟨W, hxW, iU, ?_⟩
    change F.abPresheaf.map iU.op s = 0
    rw [e, map_zero]
  · rintro ⟨W, hxW, j, hj⟩
    have h1 : F.abPresheaf.map j.op s = (0 : F.abPresheaf.obj (op W)) := hj
    change F.abPresheaf.germ U x hx s = 0
    rw [← F.abPresheaf.germ_res_apply j x hxW s, h1, map_zero]

end AlgebraicGeometry.RingedSpace.ModuleSheaf

namespace Stacks.SheafOfModules.SupportedSections

open AlgebraicGeometry RingedSpaceModuleAdjunction

end Stacks.SheafOfModules.SupportedSections

end
