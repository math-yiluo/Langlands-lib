module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Localization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Equivalence of category of modules over localization -/

@[expose] public section

universe u v

variable {R : Type u} [CommRing R] (S : Submonoid R)

open CategoryTheory

suppress_compilation

namespace ModuleCat

/-- The restricted `R`-action on a `Localization S`-module is the `algebraMap`-action,
so restriction of scalars along the localization map is a scalar tower. -/
instance (M : ModuleCat.{v} (Localization S)) :
    IsScalarTower R (Localization S) ((restrictScalars (algebraMap R (Localization S))).obj M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

end ModuleCat
