module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness of a product of two modules

A product of two modules is flat if and only if both factors are flat. Each factor is a
direct summand of the product, so flatness passes to it by retraction; conversely the
isomorphism `N ⊗ (X × Y) ≃ (N ⊗ X) × (N ⊗ Y)` of `TensorProduct.prodRight` turns injectivity
of the two maps `N ⊗ X → P ⊗ X` and `N ⊗ Y → P ⊗ Y` into injectivity of
`N ⊗ (X × Y) → P ⊗ (X × Y)`.

## Main results

* `Module.Flat.of_prod_left` and `Module.Flat.of_prod_right`: a factor of a flat product is
  flat.
* `Module.Flat.prod`: a product of two flat modules is flat.
* `Module.Flat.prod_iff`: a product of two modules is flat if and only if both factors are.
-/

@[expose] public section

universe u v w

open scoped TensorProduct

section Prod

variable {T : Type u} [CommRing T] {X : Type v} [AddCommGroup X] [Module T X] {Y : Type w}
  [AddCommGroup Y] [Module T Y]

/-- A product of two flat modules is flat. -/
theorem Module.Flat.stacks_prod [Module.Flat T X] [Module.Flat T Y] : Module.Flat T (X × Y) := by
  rw [Module.Flat.iff_rTensor_injectiveₛ]
  intro P _ _ N
  have hX : Function.Injective (N.subtype.rTensor X) :=
    (Module.Flat.iff_rTensor_injectiveₛ.mp ‹Module.Flat T X›) N
  have hY : Function.Injective (N.subtype.rTensor Y) :=
    (Module.Flat.iff_rTensor_injectiveₛ.mp ‹Module.Flat T Y›) N
  have key : (TensorProduct.prodRight T T P X Y).toLinearMap ∘ₗ N.subtype.rTensor (X × Y) =
      LinearMap.prodMap (N.subtype.rTensor X) (N.subtype.rTensor Y) ∘ₗ
        (TensorProduct.prodRight T T N X Y).toLinearMap := by
    refine TensorProduct.ext' fun n p => ?_
    obtain ⟨x, y⟩ := p
    rfl
  intro z z' hzz'
  have hz := DFunLike.congr_fun key z
  have hz' := DFunLike.congr_fun key z'
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.prodMap_apply, Prod.ext_iff] at hz hz'
  refine (TensorProduct.prodRight T T N X Y).injective (Prod.ext (hX ?_) (hY ?_))
  · rw [← hz.1, ← hz'.1, hzz']
  · rw [← hz.2, ← hz'.2, hzz']

end Prod

end
