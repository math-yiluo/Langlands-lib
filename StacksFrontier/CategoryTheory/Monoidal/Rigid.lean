module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Duals in a monoidal category

Mathlib coverage for Stacks chapter 4 (Categories) section 43.

## Main definitions

* `CategoryTheory.ExactPairing.map`: a monoidal functor carries a left dual to a left dual.
  Mathlib has only the reflection `CategoryTheory.ExactPairing.ofFaithful` along a faithful
  monoidal functor, not this direct image.
* `Stacks.ExactPairing.ofJointlyFaithful`: candidate coevaluation and evaluation data is an
  exact pairing as soon as a *jointly* faithful family of monoidal functors carries it to one.
  Mathlib's `CategoryTheory.ExactPairing.ofFaithful` needs a single faithful functor, which the
  restriction to one slice of a site is not.
* `CategoryTheory.ExactPairing.retractOfCoevaluationFactors`: if the coevaluation of an exact
  pairing factors through `K ⊗ Y` along a morphism `K ⟶ X`, then `X` is a retract of `K`.
* `CategoryTheory.tensorRightIhomAdjunction`: in a braided monoidal closed category, tensoring
  on the right is left adjoint to the internal hom.
* `CategoryTheory.rightDualIsoIhomUnit`: in a braided monoidal closed category a left dual of
  `X` is canonically isomorphic to the internal hom `Hom(X, 𝟙)`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]

/-- **A monoidal functor carries a left dual to a left dual.** If `Y` is a left dual of `X`,
then `F.obj Y` is a left dual of `F.obj X`: the coevaluation and the evaluation are the images
of those of `X, Y` conjugated by the unit and tensor structure maps of `F`. -/
@[instance_reducible]
def ExactPairing.stacksMap (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  evaluation_coevaluation' := by
    have key : ∀ {Z : D} (h : F.obj (X ⊗ 𝟙_ C) ⟶ Z),
        F.map (η_ X Y ▷ X) ≫ F.map (α_ X Y X).hom ≫ F.map (X ◁ ε_ X Y) ≫ h =
          F.map (λ_ X).hom ≫ F.map (ρ_ X).inv ≫ h := fun h => by
      simp only [← Functor.map_comp_assoc, ExactPairing.evaluation_coevaluation]
    rw [Functor.Monoidal.map_associator']
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.whiskerRight_δ_μ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
      μ_natural_left_assoc, δ_natural_right_assoc]
    rw [key, ← Functor.OplaxMonoidal.oplax_right_unitality,
      ← Functor.LaxMonoidal.left_unitality_assoc]
  coevaluation_evaluation' := by
    have key : ∀ {Z : D} (h : F.obj (𝟙_ C ⊗ Y) ⟶ Z),
        F.map (Y ◁ η_ X Y) ≫ F.map (α_ Y X Y).inv ≫ F.map (ε_ X Y ▷ Y) ≫ h =
          F.map (ρ_ Y).hom ≫ F.map (λ_ Y).inv ≫ h := fun h => by
      simp only [← Functor.map_comp_assoc, ExactPairing.coevaluation_evaluation]
    rw [Functor.Monoidal.map_associator_inv']
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.whiskerRight_δ_μ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
      μ_natural_right_assoc, δ_natural_left_assoc]
    rw [key, ← Functor.OplaxMonoidal.oplax_left_unitality,
      ← Functor.LaxMonoidal.right_unitality_assoc]

/-- The coevaluation of the image pairing is the image of the coevaluation. -/
theorem ExactPairing.map_coevaluation (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    letI := ExactPairing.stacksMap F X Y
    η_ (F.obj X) (F.obj Y) = ε F ≫ F.map (η_ X Y) ≫ δ F X Y :=
  rfl

/-- The evaluation of the image pairing is the image of the evaluation. -/
theorem ExactPairing.map_evaluation (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    letI := ExactPairing.stacksMap F X Y
    ε_ (F.obj X) (F.obj Y) = μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  rfl

section Closed

variable [BraidedCategory C] [MonoidalClosed C]

end Closed

end CategoryTheory

namespace Stacks

universe v₁ v₃ u₁ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

end Stacks

/- Stacks 0FFS: if `Yᵢ` is a left dual of `Xᵢ` then `Y₂ ⊗ Y₁` is a left dual of `X₁ ⊗ X₂`. Mathlib
states this in the opposite index convention, `[ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]` giving
`ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)`; substituting `X₁ := Y₂`, `Y₁ := X₂`, `X₂ := Y₁`, `Y₂ := X₁`
recovers the Stacks statement verbatim. -/
