module

public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictExact
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjectAffine
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.AlgebraicGeometry.FiniteTypeSubmodule.Locality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The two-chart case of the finite type extension lemma

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.FiniteTypeSubmodule

/-! ### Two generalities about kernels and cokernels -/

section Generalities

variable {C : Type*} [Category C] [Limits.HasZeroMorphisms C]

/-- The cokernel of an epimorphism is a zero object. -/
theorem isZero_cokernel_of_epi [HasZeroObject C] {A B : C} (g : A ⟶ B) [Epi g] [HasCokernel g] :
    IsZero (cokernel g) := by
  have hπ : cokernel.π g = 0 := by
    rw [← cancel_epi g, cokernel.condition, comp_zero]
  have hid : 𝟙 (cokernel g) = 0 := by
    rw [← cancel_epi (cokernel.π g), Category.comp_id, hπ, comp_zero]
  exact IsZero.of_iso (isZero_zero C) ((idZeroEquivIsoZero _) hid)

end Generalities

/-! ### Sections of a module which vanishes on an open -/

/-! ### The two-chart case -/

variable {X : Scheme.{u}}

end Stacks.AlgebraicGeometry.FiniteTypeSubmodule

end
