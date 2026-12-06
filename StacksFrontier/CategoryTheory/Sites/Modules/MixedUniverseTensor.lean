module

public import Mathlib.Algebra.Module.ULift
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The objectwise tensor product of presheaves of modules in independent universes

Let `R : Cᵒᵖ ⥤ CommRingCat.{u}` be a presheaf of commutative rings on a category `C`.  The
tensor product of two modules over a commutative ring makes sense when the two factors lie in
independent universes, the result lying in their maximum, and the same is therefore true of the
objectwise tensor product of two presheaves of `R`-modules. The canonical construction is
`PresheafOfModules.tensorObj`, with its native curried `PresheafOfModules.tensorBifunctor`.
This file supplies ordinary-module tensor helpers, generic universe lifts of presheaves of
modules, and computations for the canonical tensor product.

## Main definitions

* `ModuleCat.MixedTensor.tensorObj` is the tensor product of two modules over a commutative
  ring whose carriers lie in independent universes.
* `ModuleCat.MixedTensor.tensorLift` constructs a morphism out of it from a bilinear family of
  values, `ModuleCat.MixedTensor.tensorHom` is the action on a pair of morphisms, and
  `ModuleCat.MixedTensor.tensorMapₛₗ` the action on a pair of semilinear maps along one ring
  homomorphism.
* `ModuleCat.MixedTensor.uliftTensorLift` and
  `ModuleCat.MixedTensor.uliftTensorBilinear` pass between bilinear families of values and
  morphisms out of the universe lift of a tensor product of modules.
* `PresheafOfModules.uliftSections` raises the universe of the sections of a presheaf of modules,
  and `PresheafOfModules.ulift` is the functor doing so.
* Applying `PresheafOfModules.uliftSections` directly to `PresheafOfModules.tensorObj`
  includes the coefficient universe in the universe of the sections. Whiskering the canonical
  bifunctor with `PresheafOfModules.ulift` gives the corresponding functorial construction.

## Main results

* `ModuleCat.MixedTensor.tensor_ext` and `ModuleCat.MixedTensor.uliftTensor_ext`: a morphism
  out of a tensor product of modules, or out of its universe lift, is determined by its values
  on pure tensors.
* `PresheafOfModules.MixedTensor.tensorObj_eq` and
  `PresheafOfModules.MixedTensor.tensorHom_eq`: when the factors have sections in the universe
  of the coefficient rings, the construction here is the tensor product of the monoidal
  structure on presheaves of modules, on the nose.

## Implementation notes

The monoidal structure on `ModuleCat R` for `R : Type u` is available in the library only on
`ModuleCat.{u} R`, that is, with the universe of the modules equal to the universe of the ring,
and consequently the monoidal structure on presheaves of modules is available only on
`PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)`.  The restriction comes from the
monoidal unit: the unit object is `R` itself, so it lives in `ModuleCat.{u} R` and nowhere else.
Tensor products of objects and of morphisms, by contrast, need no such hypothesis, and neither
does the associator.  So the constructions below carry no universe hypothesis at all, while a
monoidal structure with sections outside the universe of the coefficient rings is not to be
expected: there is no unit object.

A second constraint is worth stating, since it is easy to mistake for an accident of the
construction.  `ModuleCat.{v} S` is a category at one universe `v`, so a morphism whose source
is a module with carrier in `Type (max m n)` has its target there too.  Hence a morphism out of
a tensor product cannot land in an arbitrary third universe, and a universal property of the
tensor product is a statement about targets at `max m n` exactly.  To reach a larger universe
one applies `uliftSections` to the tensor product itself. The resulting sections in
`Type (max u m n)` are used by the mixed-universe quasi-coherent tensor constructions.

Naming the definitional equation between the construction here and the library's monoidal
tensor product as `tensorObj_eq` and `tensorHom_eq` is what lets results proved for one
spelling be applied to the other without a transparency override.

`PresheafOfModules.uliftSections` is the same construction as `PresheafOfModules.uliftObj` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafIsos.lean`, which raises the
sections of a presheaf of modules in the same way but takes the amount lifted as its last
universe argument rather than its first, and carries a different downstream API
(`uliftMap` and `uliftFunctor` there, `ulift` here).  The two differ only in their
implementation; they are kept apart under distinct names rather than merged, since merging them
means rewriting the universe applications of both APIs.

## References

* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

universe m n t v v₁ u₁ u

open CategoryTheory MonoidalCategory TensorProduct

namespace ModuleCat.MixedTensor

variable {R : Type u} [CommRing R]

section

variable {M₁ : ModuleCat.{m} R} {M₂ : ModuleCat.{n} R} {M₃ : ModuleCat.{max m n} R}
  (f : M₁ → M₂ → M₃) (h₁ : ∀ x x' y, f (x + x') y = f x y + f x' y)
  (h₂ : ∀ (a : R) x y, f (a • x) y = a • f x y)
  (h₃ : ∀ x y y', f x (y + y') = f x y + f x y')
  (h₄ : ∀ (a : R) x y, f x (a • y) = a • f x y)

end

section ULift

variable {M₁ : ModuleCat.{m} R} {M₂ : ModuleCat.{n} R} {M₃ : ModuleCat.{max t m n} R}

section

variable (f : M₁ → M₂ → M₃) (h₁ : ∀ x x' y, f (x + x') y = f x y + f x' y)
  (h₂ : ∀ (a : R) x y, f (a • x) y = a • f x y)
  (h₃ : ∀ x y y', f x (y + y') = f x y + f x y')
  (h₄ : ∀ (a : R) x y, f x (a • y) = a • f x y)

end

end ULift

section Semilinear

variable {S : Type u} [CommRing S] (φ : R →+* S)

end Semilinear

end ModuleCat.MixedTensor

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C]

section ULift

variable {R₀ : Cᵒᵖ ⥤ RingCat.{u}}

end ULift

namespace MixedTensor

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}}

section

variable (M₁ : PresheafOfModules.{m} (R ⋙ forget₂ CommRingCat RingCat))
  (M₂ : PresheafOfModules.{n} (R ⋙ forget₂ CommRingCat RingCat))

@[simp] public theorem tensorObj_map_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M₁.obj X) (y : M₂.obj X) :
    ((tensorObj M₁ M₂).map f).hom (x ⊗ₜ y) = M₁.restrictₛₗ f x ⊗ₜ M₂.restrictₛₗ f y := rfl

end

section

variable {M₁ M₂ : PresheafOfModules.{m} (R ⋙ forget₂ CommRingCat RingCat)}
  {M₃ M₄ : PresheafOfModules.{n} (R ⋙ forget₂ CommRingCat RingCat)}

end

section Compatibility

variable (M₁ M₂ : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

variable {M₁ M₂} {M₃ M₄ : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}

end Compatibility

end MixedTensor

end PresheafOfModules

end
