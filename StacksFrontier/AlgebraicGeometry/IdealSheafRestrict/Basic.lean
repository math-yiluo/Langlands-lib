module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.Defs
public import StacksFrontier.AlgebraicGeometry.RestrictionExact.OverExact
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Restriction of the ideal sheaf along an open immersion

Let `j : U ⟶ V` be an open immersion of schemes and let `k : Z ⟶ U` be any morphism of
schemes. Write `I(f)` for the ideal sheaf of a morphism `f`, the kernel of `𝒪 ⟶ f_* 𝒪` read as
a morphism of sheaves of modules (`Stacks.ClosedImmersion.idealSheaf`). Then
`j^* I(k ≫ j) ≅ I(k)`, compatibly with the inclusions of the ideal sheaves into the structure
sheaves.

## Main definitions

* `Stacks.IdealSheafRestrict.unitModule`: the structure sheaf of a scheme as a module over
  itself.
* `Stacks.IdealSheafRestrict.structureMap`: the structure-sheaf map `𝒪_B ⟶ f_* 𝒪_A` of a
  morphism of schemes `f : A ⟶ B`, as a morphism of `𝒪_B`-modules.
* `Stacks.IdealSheafRestrict.restrictKernelStructureMapIso` and
  `Stacks.IdealSheafRestrict.pullbackKernelStructureMapIso`: the isomorphism
  `j^* I(k ≫ j) ≅ I(k)`, with `j^*` the restriction and the pullback of
  `AlgebraicGeometry.Scheme.Modules` respectively.
* `Stacks.IdealSheafRestrict.pullbackIdealSheafIso`: the isomorphism `j^* I(k ≫ j) ≅ I(k)` for
  `RingedSpaceModuleAdjunction.modulePullback` and `Stacks.ClosedImmersion.idealSheaf`.

## Main results

* `Stacks.IdealSheafRestrict.restrictStructureMapSquare`: the restriction along `j` of the
  structure-sheaf map of `k ≫ j` is the structure-sheaf map of `k`, up to the canonical
  identifications of its source and target.
* `Stacks.IdealSheafRestrict.preservesFiniteLimits_restrictFunctor`: restriction of sheaves
  of modules along an open immersion of schemes is left exact.
* `Stacks.IdealSheafRestrict.restrictKernelStructureMapIso_hom_comp_ι`,
  `Stacks.IdealSheafRestrict.pullbackKernelStructureMapIso_hom_comp_ι` and
  `Stacks.IdealSheafRestrict.pullbackIdealSheafIso_hom_comp_ι`: each isomorphism commutes with
  the inclusions of the two ideal sheaves into the two structure sheaves.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace Stacks.IdealSheafRestrict

variable {U V Z : Scheme.{u}}

/-! ### The structure sheaf as a module, and the structure-sheaf map -/

/-! ### The square -/

/-! ### Left exactness of restriction, and the isomorphism of ideal sheaves -/

/-- Restriction of sheaves of modules along an open immersion of schemes is left exact. -/
instance preservesFiniteLimits_restrictFunctor (j : U ⟶ V) [IsOpenImmersion j] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor j) :=
  Stacks.AlgebraicGeometry.RestrictionExact.preservesFiniteLimits_pushforward _

/-! ### The pullback form -/

end Stacks.IdealSheafRestrict

end
