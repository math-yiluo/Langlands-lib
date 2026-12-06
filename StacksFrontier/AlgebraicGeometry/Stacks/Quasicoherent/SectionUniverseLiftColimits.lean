module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import StacksFrontier.CategoryTheory.Sites.Modules.MixedUniverseTensor
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Raising the universe of the sections by an arbitrary amount

Raising the universe of the sections of a sheaf of modules carries a global presentation in the
sense of Stacks 03DE(6), and hence quasi-coherence in the sense of Stacks 03DL(6), upwards by an
*arbitrary* amount. To that end it shows that raising the universe of the sections of a sheaf of
modules preserves colimits.

## Main definitions

* `SheafOfModules.uliftForPresentationFunctor`: raising the universe of the sections of a sheaf
  of modules, as a functor.
* `PresheafOfModules.sheafificationUliftObjNatIso`:
  `PresheafOfModules.sheafificationUliftObjIso` as an isomorphism of functors.

## Main results

* `ModuleCat.preservesColimitsOfSize_uliftFunctor` and
  `PresheafOfModules.preservesColimitsOfSize_ulift`,
  `PresheafOfModules.preservesFiniteColimits_ulift`: raising the universe of the sections of a
  module, resp. of a presheaf of modules, preserves colimits.
* `SheafOfModules.preservesColimitsOfSize_uliftForPresentationFunctor` and
  `SheafOfModules.preservesFiniteColimits_uliftForPresentationFunctor`: **raising the universe of
  the sections of a sheaf of modules preserves colimits.**
* `CategoryTheory.Limits.isColimit_cofan_ulift`: a coproduct of copies of an object stays one
  after the index type is replaced by its universe lift.
* `SheafOfModules.hasGlobalPresentation_uliftForPresentation'` and
  `SheafOfModules.isQuasicoherentOnSite_uliftForPresentation'`: **a global presentation, resp.
  quasi-coherence, of a sheaf of modules is one of the universe lift of its sections, by an
  arbitrary amount.**

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t ku kv

namespace CategoryTheory.Limits

end CategoryTheory.Limits

namespace ModuleCat

end ModuleCat

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R₀ : Cᵒᵖ ⥤ RingCat.{r}}

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- Raising the universe of the sections of a sheaf of modules, as a functor; its action on
morphisms is `SheafOfModules.uliftForPresentationMap`. -/
noncomputable def uliftForPresentationFunctor :
    SheafOfModules.{m} R ⥤ SheafOfModules.{max t m} R where
  obj M := uliftForPresentation.{u, v, r, m, t} M
  map f := uliftForPresentationMap.{u, v, r, m, t} f
  map_id _ := uliftForPresentationMap_id _
  map_comp _ _ := uliftForPresentationMap_comp _ _

/-- Raising the universe of the sections preserves zero morphisms. -/
instance preservesZeroMorphisms_uliftForPresentationFunctor :
    (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext _ _
    exact ULift.ext rfl

end SheafOfModules

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}}

section

variable {R₀ : Cᵒᵖ ⥤ RingCat.{r}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasWeakSheafify J AddCommGrpCat.{m}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}]
  [HasWeakSheafify J AddCommGrpCat.{max t m}]

end

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

section

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max r m}]
  [HasWeakSheafify J AddCommGrpCat.{max r m}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max r m t}]
  [HasWeakSheafify J AddCommGrpCat.{max r m t}]

end

end SheafOfModules

end
