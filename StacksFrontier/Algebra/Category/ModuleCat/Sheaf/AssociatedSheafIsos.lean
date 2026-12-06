module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ChangeOfRingsAdjunction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Universe lifts of sheaves of modules, and the comparison of constructions (1) and (3) of 01BH

Let `(X, 𝒪_X)` be a ringed space, let `α : R → Γ(X, 𝒪_X)` be a ring homomorphism and let `M` be
an `R`-module. Of the constructions of the associated sheaf of `𝒪_X`-modules — pullback along
`π : X → ({*}, R)`, the cokernel of a presentation matrix over `𝒪_X`, and the sheafification of
`U ↦ 𝒪_X(U) ⊗_R M` — this file identifies the first with the third, naturally in `M`, together
with the equation that characterizes the comparison. It also constructs the universe lifts of
presheaves and sheaves of modules, and shows that sheafification commutes with them.

## Main definitions

* `PresheafOfModules.uliftObj`, `PresheafOfModules.uliftMap` and
  `PresheafOfModules.uliftFunctor`: the universe lift of a presheaf of modules, lifting the
  section modules and keeping the presheaf of rings.
* `SheafOfModules.uliftObj` and `SheafOfModules.uliftFunctor`: the same for sheaves of modules.
* `PresheafOfModules.uliftSheafifyUnit` and `PresheafOfModules.sheafifyULiftHom`: the
  comparison morphism `sheafify (ULift M₀) ⟶ ULift (sheafify M₀)`.
* `Stacks.AssociatedSheaf.associatedPresheafFunctor` and
  `Stacks.AssociatedSheaf.moduleSheafification`: construction (3) split as the tensor presheaf
  followed by module sheafification.
* `Stacks.AssociatedSheaf.tensorUnitSection`: the section `1 ⊗ m` of construction (3) on an
  open `U`.
* `Stacks.AssociatedSheaf.pointRing`: the ring map `R → 𝒪_{pt}({*})`.
* `Stacks.AssociatedSheaf.coefficientPointModuleFunctor`: construction (3) on the coefficient
  point, i.e. an `R`-module regarded as a sheaf of modules on `({*}, R)`.

## Main results

* `PresheafOfModules.isIso_sheafifyULiftHom`: sheafification commutes with the universe lift of
  a presheaf of modules.
* `Stacks.AssociatedSheaf.tensorUnitSection_eq_toSheafify`: `tensorUnitSection` is the image of
  `1 ⊗ m` under the sheafification map of the underlying presheaves of abelian groups.
* `Stacks.AssociatedSheaf.associatedSheafAdjunction_unit_app_tensorUnitSection`: the unit of the
  tensor-sheafification adjunction sends `m` to the section `1 ⊗ m`.
* `Stacks.AssociatedSheaf.uliftAssociatedPresheafIso` and `uliftAssociatedSheafIso`: lifting the
  module universe does not change construction (3), and
  `uliftAssociatedSheafIso_hom_app_tensorUnitSection` computes the comparison on `1 ⊗ m`.
* `Stacks.AssociatedSheaf.pushforwardGlobalSectionsIso`: pushforward along `π` followed by
  global sections on the coefficient point is global sections on `X` with scalars restricted
  along `α`.
* `Stacks.AssociatedSheaf.associatedSheafPullbackIso`: the comparison of (1) and (3) at a module
  universe containing that of `R`, and `associatedSheafPullbackIso_hom_app_apply`, its
  characterizing equation.
* `Stacks.AssociatedSheaf.pullbackAssociatedSheafIso`: pullback along `π` of `M` regarded as a
  sheaf of modules on the coefficient point is construction (3), naturally in `M`, at an
  arbitrary module universe; and `pullbackAssociatedSheafIso_hom_app_apply`, which pins it down
  by sending the image of `1 ⊗ m` under the unit of `π^* ⊣ π_*` to `1 ⊗ m`.
* `Stacks.AssociatedSheaf.associatedSheafULiftIso`: the universe lift of construction (3) on `M`
  is construction (3) on the universe lift of `M`.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v₁ u₁ w z t u v

namespace PresheafOfModules

section ULift

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

end ULift

end PresheafOfModules

namespace CategoryTheory.Presheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {F G : Cᵒᵖ ⥤ AddCommGrpCat.{z}} (f : F ⟶ G)

end CategoryTheory.Presheaf

namespace SheafOfModules

section ULift

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

end ULift

end SheafOfModules

namespace PresheafOfModules

section SheafifyULift

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max z t}]
  [HasWeakSheafify J AddCommGrpCat.{max z t}]

end SheafifyULift

end PresheafOfModules

namespace Stacks.AssociatedSheaf

open AlgebraicGeometry
open scoped TensorProduct

section Comparison

variable (X : RingedSpace.{u, u}) {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- Module sheafification on `X`, in any module universe containing the universe of `X`. -/
abbrev moduleSheafification :
    PresheafOfModules.{max u v} (structureSheafRing X).obj ⥤
      SheafOfModules.{max u v} (structureSheafRing X) :=
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  PresheafOfModules.sheafification.{max u v}
    (R := structureSheafRing X)
    (𝟙 (structureSheafRing X).obj)

/-- The image of `1 ⊗ m` under the canonical map into construction (3) on an open `U`. -/
def tensorUnitSection (M : ModuleCat.{v} R) (U : (Opens X.carrier)ᵒᵖ) (m : M) :
    (associatedSheaf X α M).val.obj U :=
  letI := hasModuleSheafify.{u, v} X
  letI := moduleSheafifyWEqualsLocallyBijective.{u, v} X
  letI : Algebra R (X.presheaf.obj U) := ((globalSectionsMap X α).app U).hom.toAlgebra
  PresheafOfModules.Hom.app
    ((PresheafOfModules.sheafificationAdjunction.{max u v}
      (R := structureSheafRing X)
      (𝟙 (structureSheafRing X).obj)).unit.app
        (associatedPresheaf X α M)) U ((1 : X.presheaf.obj U) ⊗ₜ[R] m)

section PointComparison

section ULiftSheaf

end ULiftSheaf

end PointComparison

end Comparison

end Stacks.AssociatedSheaf

end
