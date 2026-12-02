import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.CompletionPadic
import Langlands.Group.GL.LocalFieldTopology

/-! # Finite local groups for base-change test functions -/

noncomputable section

universe u

open Topology

namespace Langlands.TraceFormula

open Langlands.Global

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L] [FiniteDimensional K L]
  (v : FinitePlace K) (n : ℕ)

local notation "A" => FiniteCompletion K v
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)

private local instance : Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- The two actual matrix groups at a finite base place are Hausdorff,
locally compact and totally disconnected. -/
def FiniteBaseChangeLocalGroupsStatement : Prop :=
  have := ‹FiniteDimensional K L›;
  T2Space (GeneralLinear n A) ∧ LocallyCompactSpace (GeneralLinear n A) ∧
    TotallyDisconnectedSpace (GeneralLinear n A) ∧
  T2Space (GeneralLinear n B) ∧ LocallyCompactSpace (GeneralLinear n B) ∧
    TotallyDisconnectedSpace (GeneralLinear n B)

theorem finiteBaseChangeLocalGroups : FiniteBaseChangeLocalGroupsStatement K L v n := by
  let : ValuativeRel A := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField A := (CompletionPadic.topologicalData v).localField
  let : TotallyDisconnectedSpace A := LocalFieldTopology.totallyDisconnectedSpace A
  let : IsModuleTopology A B := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite A B := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let b := Module.finBasis A B
  let e : B ≃ₜ (Fin (Module.finrank A B) → A) :=
    { toEquiv := b.equivFun.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  let : TotallyDisconnectedSpace B :=
    e.isEmbedding.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) B) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → B))
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) B) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → B))
  refine ⟨LocalFieldTopology.generalLinear_t2Space A n,
    LocalFieldTopology.generalLinear_locallyCompactSpace A n,
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace A n, inferInstance,
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace, ?_⟩
  exact ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
    Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end Langlands.TraceFormula
