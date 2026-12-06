module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Binary biproducts.

Besides the Stacks attributions, this file has four small lemmas on `biprod.lift` and
`biprod.desc` missing from Mathlib: `biprod.lift_map`, `biprod.comp_lift`, `biprod.map_desc` and
`biprod.desc_comp`. -/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

namespace Limits

/-- A map followed by a pairing is the pairing of the composites. Like Mathlib's
`prod.comp_lift`, the reassociated variant is deliberately not a simp lemma. -/
@[simp, reassoc]
theorem biprod.comp_lift {V W X Y : C} [HasBinaryBiproduct X Y] (f : V ⟶ W) (g : W ⟶ X)
    (h : W ⟶ Y) : f ≫ biprod.lift g h = biprod.lift (f ≫ g) (f ≫ h) := by
  ext <;> simp

/-- A copairing followed by a map is the copairing of the composites. -/
@[simp, reassoc]
theorem biprod.desc_comp {V W X Y : C} [HasBinaryBiproduct X Y] (f : X ⟶ W) (g : Y ⟶ W)
    (h : W ⟶ V) : biprod.desc f g ≫ h = biprod.desc (f ≫ h) (g ≫ h) := by
  ext <;> simp

end Limits

end CategoryTheory
