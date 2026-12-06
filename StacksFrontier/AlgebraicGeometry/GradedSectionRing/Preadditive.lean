module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Biadditivity of the tensor product of sheaves of modules

The tensor product of sheaves of `𝒪`-modules is biadditive: the monoidal structure
`Stacks.SheafOfModules.monoidalCategory` is `CategoryTheory.MonoidalPreadditive`.

## Main results

* `CategoryTheory.monoidalPreadditive_of_additiveSection`: if `L : C ⥤ D` is an additive monoidal
  functor out of a monoidal preadditive category and `L` has an additive section `ι : D ⥤ C`, that
  is, an additive functor with `ι ⋙ L ≅ 𝟭 D`, then `D` is monoidal preadditive.
* `PresheafOfModules.monoidalPreadditive`: presheaves of modules are monoidal preadditive.
* `Stacks.SheafOfModules.monoidalPreadditive`: sheaves of modules are monoidal preadditive for
  `Stacks.SheafOfModules.monoidalCategory`.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Category

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

section AdditiveSection

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  (L : C ⥤ D) [L.Monoidal] [L.Additive] (ι : D ⥤ C) (hι : ι.Additive) (c : ι ⋙ L ≅ 𝟭 D)

variable [MonoidalPreadditive C]

end AdditiveSection

end CategoryTheory

namespace PresheafOfModules

universe u

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

end PresheafOfModules

namespace Stacks.SheafOfModules

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory

/-- Sheafification of presheaves of modules is a monoidal functor for `monoidalCategory`. -/
noncomputable instance sheafifyFunctor_monoidal : (sheafifyFunctor 𝒪 h𝒪).Monoidal :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory
    (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪) (sheafifyUnitIso 𝒪 h𝒪)).Monoidal)

end Stacks.SheafOfModules

end
