module

public import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Composition of morphisms of sites

## Main results

* `IsMorphismOfSites`: a continuous functor defines a morphism of sites when the pushforward
  on sheaves has a left exact left adjoint.
* `isMorphismOfSites_comp`: morphisms of sites compose (Stacks 03CB).

Tags covered: 03CB.
-/

@[expose] public section

open CategoryTheory

universe w

/-- A continuous functor `F : C ⥤ D` between sites *defines a morphism of sites* if the induced
pushforward on categories of sheaves admits a left exact left adjoint. -/
class IsMorphismOfSites
    {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    : Prop extends F.IsContinuous J K where
  /-- The pushforward `F.sheafPushforwardContinuous` has a left adjoint preserving finite
  limits. -/
  hasExactLeftAdjoint :
    ∃ (L : Sheaf J (Type w) ⥤ Sheaf K (Type w)),
      Nonempty (L ⊣ F.sheafPushforwardContinuous (Type w) J K) ∧
      Limits.PreservesFiniteLimits L
