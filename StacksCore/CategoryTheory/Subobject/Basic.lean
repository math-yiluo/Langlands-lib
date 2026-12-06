module

public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Subobjects. -/

@[expose] public section

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- The adjunction `exists f ⊣ pullback f` between subobject lattices, in `≤` form:
`f(X') ⊆ Y'` if and only if `X' ⊆ f⁻¹(Y')`. -/
lemma exists_le_iff_le_pullback [HasImages C] [HasPullbacks C] {X Y : C} (f : X ⟶ Y)
    (X' : Subobject X) (Y' : Subobject Y) :
    («exists» f).obj X' ≤ Y' ↔ X' ≤ (pullback f).obj Y' :=
  (existsPullbackAdj f).gc.le_iff_le

end CategoryTheory.Subobject
