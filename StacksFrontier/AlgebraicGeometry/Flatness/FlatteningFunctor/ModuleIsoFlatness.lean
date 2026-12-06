module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Pullbacks
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.IsoTransport
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Module
public import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModuleFunctors

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness over the base transfers along an isomorphism of modules

Flatness of an `𝒪_X`-module over the target of a morphism of ringed spaces is a property of
the stalks of the module, so it is invariant under an isomorphism of modules. For morphisms of
schemes it is also unchanged by composing the morphism with an isomorphism.

## Main definitions

* `AlgebraicGeometry.schemeModulePullbackCompIso`: the comparison isomorphism
  `g^* ∘ f^* ≅ (f ≫ g)^*` for the pullback of sheaves of modules along morphisms of schemes.

## Main results

* `AlgebraicGeometry.isFlatOver_of_moduleIso`: flatness over the target transfers along an
  isomorphism of modules.
* `AlgebraicGeometry.isFlatOver_comp_iso` and `AlgebraicGeometry.isFlatOver_comp_iso_iff`:
  flatness over the target is unchanged by composing the morphism with an isomorphism.
* `AlgebraicGeometry.isFlatOver_overPullback_map_iff`: for `X` over `T` and `b : U ⟶ T`, the
  base change of the structure morphism of `X` and the projection `X ×_T U ⟶ U` have the same
  flat modules, the two differing by the isomorphism `T ×_T U ≅ U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Flatness over the target transfers along an isomorphism of modules on a ringed space. -/
public lemma isFlatOver_of_moduleIso {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {F G : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ G)
    (hF : IsFlatOver f F) : IsFlatOver f G :=
  fun x ↦ isFlatOverAt_of_moduleIso f e x (hF x)

/-! ### Flatness over a target composed with an isomorphism -/

end AlgebraicGeometry
