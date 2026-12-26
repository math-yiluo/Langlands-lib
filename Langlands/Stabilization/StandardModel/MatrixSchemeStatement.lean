import Langlands.Stabilization.StandardModel.SigmaStatement
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.Characters

/-! # Complex matrix groups and their tori as group schemes -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

local notation "CBase" => Spec (CommRingCat.of ℂ)

/-- A single closed realization of a connected reductive matrix group, compatible
with every torus chart, its characters, normalizer and full centralizer. -/
def MatrixSchemeStatement : Prop :=
  ∀ {n : ℕ} (H : Subgroup (ComplexGL n)), Reductive H → neutral H = H →
    ∃ (G : GroupScheme CBase) (ρ : MatrixRepresentation G (Fin n)),
      IsConnectedReductive G ∧ IsClosedSubgroup ρ ∧ ρ.rationalMatrix.range = H ∧
      ∀ (T : Subgroup (ComplexGL n)) (c : TorusChart T), T ≤ H →
        ∃ (S : CommGroupScheme CBase) (i : S.toGrp ⟶ G),
          IsSplitTorus S.toGrp ∧ IsClosedSubgroup i ∧
          ((∀ U, T ≤ U → U ≤ H → Nonempty (TorusChart U) → U = T) → IsMaximalTorus i) ∧
          (∀ x : rationalPoints G,
            (x ∈ normalizerPoints i ↔ ρ.rationalMatrix x ∈ Subgroup.normalizer (T : Set _)) ∧
            (x ∈ centralizerPoints i ↔ ρ.rationalMatrix x ∈ Subgroup.centralizer (T : Set _))) ∧
          ∃ (e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp)
            (X : (Fin c.rank → ℤ) ≃ₗ[ℤ] characterLattice S),
            (∀ z, ρ.rationalMatrix (rationalPoints.map i (e z)) = (c.coord z).val) ∧
            ∀ α z, (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
              (X α)) (e z) : ℂ) = torusCharacter α z

end Langlands.Stabilization.StandardModel
