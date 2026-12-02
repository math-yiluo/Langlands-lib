import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology
import Langlands.TraceFormula.DivisionAutomorphicGlobalization

/-! # Topological algebra charts for local points of division units -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.GroupScheme

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] (v : Langlands.Global.FinitePlace K)
  {B : Type} [Ring B] [Algebra (FiniteCompletion K v) B] [TopologicalSpace B]
  [IsModuleTopology (FiniteCompletion K v) B]

local notation "P" => FiniteCompletion K v
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A chart of the completed algebra induces a topological group equivalence
from the actual local points to the units of its target. -/
def finiteAlgebraLocalChartContinuousEquiv (e : P ⊗[K] A ≃ₐ[P] B) :
    PlaceGroupPoints K G (.inr v) ≃ₜ* Bˣ := by
  letI : TopologicalSpace (P ⊗[K] A) := moduleTopology P _
  letI : IsModuleTopology P (P ⊗[K] A) := ⟨rfl⟩
  let : ContinuousAdd B := IsModuleTopology.toContinuousAdd P B
  let : ContinuousAdd (P ⊗[K] A) := IsModuleTopology.toContinuousAdd P _
  let f : (P ⊗[K] A)ˣ ≃ₜ* Bˣ :=
    { toMulEquiv := Units.mapEquiv e.toMulEquiv
      continuous_toFun := (IsModuleTopology.continuous_of_linearMap e.toLinearMap).units_map _
      continuous_invFun := (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap).units_map _ }
  exact (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := P) (Module.finBasis K A)).trans f

/-- On scalars the completed algebra chart is the base-field algebra map. -/
@[simp] theorem finiteAlgebraLocalChartContinuousEquiv_scalar (e : P ⊗[K] A ≃ₐ[P] B) (t : Pˣ) :
    finiteAlgebraLocalChartContinuousEquiv K A v e
      (algebraUnitsScalar K A (placeCompletion K (.inr v)) t) =
      Units.map (algebraMap P B).toMonoidHom t := by
  let E := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis K A) (CommAlgCat.of K P)
  change Units.mapEquiv e.toMulEquiv
    (E (E.symm (Units.map (algebraMap P (P ⊗[K] A)).toMonoidHom t))) = _
  rw [E.apply_symm_apply]
  apply Units.ext
  exact e.commutes (t : P)

end Langlands.TraceFormula
