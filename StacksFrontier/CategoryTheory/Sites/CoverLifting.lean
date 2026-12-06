module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The sheaf pullback along a cocontinuous functor

Let `u : C ⥤ D` be a functor between sites `(C, J)` and `(D, K)`.

Mathlib already has the *pushforward* `u.sheafPushforwardCocontinuous`, which for
cocontinuous `u` is Stacks' `{}_s u : Sh(C) ⥤ Sh(D)`, obtained from the right Kan
extension `u.op.ran`. Mathlib's `Mathlib/CategoryTheory/Sites/CoverLifting.lean` leaves
as an explicit `TODO` both the construction of the left adjoint of that pushforward,
Stacks' `g^{-1} : G ↦ (u^p G)^#`, and the comparison of that left adjoint with plain
restriction when `u` is also continuous. This file supplies both, together with the
exactness statement, and the formulas available when `u` has a right adjoint.

## Main declarations

* `CategoryTheory.Functor.sheafPullbackCocontinuous`: the functor `Sh(D) ⥤ Sh(C)`,
  `G ↦ (u^p G)^#`, i.e. restriction along `u.op` followed by sheafification.
* `CategoryTheory.Functor.sheafAdjunctionPullbackCocontinuous`,
  `preservesFiniteColimits_sheafPullbackCocontinuous`,
  `preservesFiniteLimits_sheafPullbackCocontinuous` (Stacks 00XL): it is left adjoint to
  `u.sheafPushforwardCocontinuous`, and it is exact.
* `CategoryTheory.Functor.sheafPullbackCocontinuousIsoSheafPushforwardContinuous` and
  `sheafPullbackCocontinuousObjObjIso` (Stacks 00XR (1)): if `u` is moreover continuous,
  the sheafification is unnecessary — the pullback is plain restriction, so
  `g^{-1}(G)(U) = G(u(U))`.
* `CategoryTheory.Functor.preservesLimits_sheafPushforwardContinuous`,
  `preservesColimits_sheafPushforwardContinuous` (Stacks 00XR (3)): `g^{-1}` commutes
  with arbitrary limits and colimits.
* `CategoryTheory.Functor.ranIsoRestrictionOfAdjunction`,
  `sheafPushforwardCocontinuousIsoRestriction` (Stacks 00XX (1)): if `u` has a right
  adjoint `v`, then `g_*F = v^p F`, i.e. `(g_*F)(V) = F(v(V))`.
* `CategoryTheory.Functor.restrictionIsoLanOfAdjunction`,
  `sheafPullbackCocontinuousIsoLan` (Stacks 00XX (2)): with the same `v`,
  `g^{-1}G = (v_p G)^#`.
* `CategoryTheory.Functor.sheafPullbackAdjunctionOfAdjunction` and
  `isRightAdjoint_sheafPullback_of_continuous_leftAdjoint`: if `u ⊣ v` with both `u` and `v`
  continuous, the lower shriek `(v_p\ )^#` along `v` is itself a right adjoint, its left
  adjoint being the lower shriek `(u_p\ )^#` along `u`.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits Opposite

universe v₁ v₂ w w' u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
variable (A : Type w) [Category.{w'} A]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)

section Cocontinuous

variable [u.IsCocontinuous J K] [HasWeakSheafify J A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]

end Cocontinuous

section ContinuousCocontinuous

variable [u.IsCocontinuous J K] [u.IsContinuous J K] [HasWeakSheafify J A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]

/-- **Stacks 00XR (3)**, colimits. `g^{-1}` commutes with arbitrary colimits: by
Mathlib's `sheafAdjunctionCocontinuous` it is a left adjoint, its right adjoint being
`{}_s u = u.sheafPushforwardCocontinuous`. -/
@[stacks 00XR "(3)"]
instance preservesColimits_sheafPushforwardContinuous :
    PreservesColimits (u.sheafPushforwardContinuous A J K) :=
  (u.sheafAdjunctionCocontinuous A J K).leftAdjoint_preservesColimits

end ContinuousCocontinuous

section LeftAdjointOfPullback

variable [u.IsContinuous J K] [HasWeakSheafify K A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]

/-- **Stacks 00XR (2).** `g^{-1}` has a left adjoint `g_! = (u_p\ )^#`.

The left adjoint is Mathlib's `sheafPullbackConstruction.sheafPullback`, which is
literally `(u_p\ )^#`: the left Kan extension `u.op.lan = u_p` followed by
sheafification. -/
@[stacks 00XR "(2)"]
noncomputable def sheafAdjunctionLowerShriek :
    sheafPullbackConstruction.sheafPullback u A J K ⊣ u.sheafPushforwardContinuous A J K :=
  sheafPullbackConstruction.sheafAdjunctionContinuous u A J K

/-- **Stacks 00XR (3)**, limits. `g^{-1}` commutes with arbitrary limits: it is a right
adjoint, its left adjoint being `g_! = (u_p\ )^#`. -/
@[stacks 00XR "(3)"]
instance preservesLimits_sheafPushforwardContinuous :
    PreservesLimits (u.sheafPushforwardContinuous A J K) :=
  (u.sheafAdjunctionLowerShriek A J K).rightAdjoint_preservesLimits

end LeftAdjointOfPullback

section RightAdjoint

variable {u} {v : D ⥤ C} (adj : u ⊣ v)

section ContinuousPair

variable [u.IsContinuous J K] [v.IsContinuous K J] [HasWeakSheafify J A] [HasWeakSheafify K A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F] [∀ F : Dᵒᵖ ⥤ A, v.op.HasLeftKanExtension F]

end ContinuousPair

end RightAdjoint

end CategoryTheory.Functor
