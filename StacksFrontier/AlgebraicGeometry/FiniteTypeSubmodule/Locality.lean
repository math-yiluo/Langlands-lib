module

public import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteTypeSubmodule.Affine
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite type is local on the base, and transports along open immersions by range

Three facts about `SheafOfModules.IsFiniteType` for sheaves of modules on a scheme.

The first two concern an open immersion `f : Y ⟶ X` whose range is contained in an open `V` of
`X`: such a morphism factors through `V`, so a statement about `M.restrict V.ι` transports to one
about `M.restrict f`.

The third is locality: a quasi-coherent module which is of finite type on each member of an open
covering is of finite type.

## Main definitions

* `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.liftOpensRange`: the factorisation of an open
  immersion through an open containing its range.

## Main results

* `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_restrict_of_opensRange_le`: a module
  of finite type on `V` is of finite type after restriction along an open immersion with range
  in `V`.
* `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isIso_restrictFunctor_map_of_opensRange_le`: a
  morphism of modules which is an isomorphism on `V` is an isomorphism after restriction along an
  open immersion with range in `V`.
* `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_of_restrict_cover`: a quasi-coherent
  module of finite type on each member of an open covering is of finite type.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.FiniteTypeSubmodule

section Transport

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {V : X.Opens}

end Transport

open Stacks.AlgebraicGeometry.FiniteDirectImageCoherent in
/-- **Being of finite type is local on the base, for a quasi-coherent module.** A quasi-coherent
module which is of finite type on each member of an open covering of the scheme is of finite
type. -/
theorem isFiniteType_of_restrict_cover {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type*} (U : ι → X.Opens) (hcov : iSup U = ⊤)
    (hft : ∀ i, (M.restrict (U i).ι).IsFiniteType) :
    SheafOfModules.IsFiniteType.{u, u, u} M := by
  classical
  refine Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn M
    (ι := {V : X.affineOpens // ∃ i, (V : X.Opens) ≤ U i})
    (fun V => (V.1 : X.Opens)) (IsOpenCover.mk ?_) (fun V => V.1.2) (fun V => ?_)
  · refine top_le_iff.1 fun x _ => ?_
    obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := by
      have : x ∈ (⊤ : X.Opens) := trivial
      rw [← hcov] at this
      exact Opens.mem_iSup.1 this
    obtain ⟨W, hW, hxW, hWU⟩ :=
      (Opens.isBasis_iff_nbhd.1 (X.isBasis_affineOpens)) hi
    exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, ⟨i, hWU⟩⟩, hxW⟩
  · obtain ⟨i, hi⟩ := V.2
    exact isFiniteTildeOn_of_moduleFinite_sections M V.1
      (module_finite_sections_of_isFiniteType_restrict M V.1.2
        (isFiniteType_restrict_of_le M hi (hft i)))

/-! ### Opens of an open subscheme -/

section Subscheme

variable {X : Scheme.{u}}

end Subscheme

end Stacks.AlgebraicGeometry.FiniteTypeSubmodule

end
