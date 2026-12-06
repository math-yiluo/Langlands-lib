module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Two spellings of `j_{U!} O_U`, and the isomorphism between them

The extension by zero of the structure sheaf of the localised site `C/U` is the sheafification of
a presheaf of free modules on the arrows into `U`, with a `ULift` raising the module universe
above the hom-sets of the site. There are two such presheaves:

* `Stacks.SheafOfModules.extensionByZeroUnitPresheaf`, with sections `ULift (X ⟶ U) →₀ R(X)`;
* `Stacks.SheafOfModules.extensionByZeroUnitPresheafULift`, with sections
  `ULift ((X ⟶ U) →₀ R(X))`.

We construct the isomorphism between them and between their sheafifications
`extensionByZeroUnit` and `extensionByZeroUnitULift`.

## Main definitions

* `Stacks.SheafOfModules.presheafULift`: the functor
  `PresheafOfModules.{v} R ⥤ PresheafOfModules.{max v t} R` raising the universe of the values of
  a presheaf of modules by wrapping them in `ULift`.
* `Stacks.SheafOfModules.moduleULift`: the same for sheaves of modules.
* `Stacks.SheafOfModules.extensionByZeroUnitPresheafBase`: the presheaf with sections
  `(X ⟶ U) →₀ R(X)`.
* `Stacks.SheafOfModules.extensionByZeroUnitULift`: the sheafification of
  `presheafULift.obj extensionByZeroUnitPresheafBase`.
* `Stacks.SheafOfModules.extensionByZeroUnitPresheafULiftIso`: the isomorphism
  `extensionByZeroUnitPresheaf R U ≅ presheafULift.obj (extensionByZeroUnitPresheafBase R U)`.
* `Stacks.SheafOfModules.extensionByZeroUnitULiftIso`: the isomorphism
  `extensionByZeroUnitULift R U ≅ extensionByZeroUnit R U`.

## References

* [Stacks Project, Tag 0G1V](https://stacks.math.columbia.edu/tag/0G1V)
* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
-/

@[expose] public section

open CategoryTheory Opposite

namespace Stacks.SheafOfModules

/-! ### Raising the universe of the values of a presheaf of modules -/

/-- Raise the universe of the values of a presheaf of modules, keeping the site and the
coefficient ring presheaf fixed: the sections over `X` become `ULift (M(X))`. -/
noncomputable def presheafULift.{t, v, w, u₁, v₁}
    {C : Type u₁} [Category.{v₁} C] (R : Cᵒᵖ ⥤ RingCat.{w}) :
    PresheafOfModules.{v} R ⥤ PresheafOfModules.{max v t} R where
  obj M :=
    letI : ∀ X, Module (R.obj X) ((M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{t}).obj X) :=
      fun X => inferInstanceAs (Module _ (ULift.{t} (M.obj X)))
    PresheafOfModules.ofPresheaf (M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{t})
      (fun _ _ f r x => congrArg ULift.up (M.map_smul f r x.down))
  map f :=
    { app := fun X => (ModuleCat.uliftFunctor.{t} _).map (f.app X)
      naturality := fun g => by
        ext x
        exact congrArg ULift.up (congrArg (fun φ => φ x.down) (f.naturality g)) }

/-- Raise the universe of the values of a sheaf of modules: the sections over `X` become
`ULift (M(X))`. -/
noncomputable def moduleULift.{t, v, w, u₁, v₁}
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w}) :
    SheafOfModules.{v} R ⥤ SheafOfModules.{max v t} R where
  obj M :=
    { val := (presheafULift.{t} R.obj).obj M.val
      isSheaf := Presheaf.isSheaf_comp_of_isSheaf _ _ AddCommGrpCat.uliftFunctor M.isSheaf }
  map f := ⟨(presheafULift.{t} R.obj).map f.val⟩

universe u₁ v₁ w t

variable {C : Type u₁} [Category.{v₁} C]

/-! ### The second spelling of the extension by zero of the structure sheaf -/

section Base

variable (R : Cᵒᵖ ⥤ RingCat.{w})

end Base

/-! ### The comparison isomorphism -/

section Compare

variable (R : Cᵒᵖ ⥤ RingCat.{w})

end Compare

section Sheaf

variable {J : GrothendieckTopology C}

end Sheaf

end Stacks.SheafOfModules

end
