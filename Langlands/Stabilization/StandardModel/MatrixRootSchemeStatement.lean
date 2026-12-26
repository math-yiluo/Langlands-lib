import Langlands.Stabilization.StandardModel.SigmaStatement
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.Characters

/-! # Matrix tangent weights and scheme roots -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

local notation "CBase" => Spec (CommRingCat.of ℂ)

/-- In a closed realization matching the chart on points and characters, the Lie
weight spaces correspond to the matrix tangent weight spaces. -/
def MatrixRootSchemeStatement : Prop :=
  ∀ {n : ℕ} (H T : Subgroup (ComplexGL n)) (c : TorusChart T)
    (G : GroupScheme CBase) (ρ : MatrixRepresentation G (Fin n))
    (hG : IsConnectedReductive G), IsClosedSubgroup ρ → ρ.rationalMatrix.range = H →
    ∀ (S : CommGroupScheme CBase) (i : S.toGrp ⟶ G),
      IsSplitTorus S.toGrp → IsClosedSubgroup i →
      ∀ (e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp)
        (X : (Fin c.rank → ℤ) ≃ₗ[ℤ] characterLattice S),
        (∀ z, ρ.rationalMatrix (rationalPoints.map i (e z)) = (c.coord z).val) →
        (∀ α z, (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
          (X α)) (e z) : ℂ) = torusCharacter α z) →
        haveI := hG.isAffineHom
        (∀ α, IsRoot H c α ↔ X α ∈ GroupScheme.roots i) ∧
        ∃ L : Additive (lieKernel G ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
          Function.Injective L ∧ Set.range L = {Y | Tangent H Y} ∧
          ∀ α Y, Y ∈ weightSpace i (X α) ↔
            ∀ z, (c.coord z).val.val * L Y = torusCharacter α z • (L Y * (c.coord z).val.val)

end Langlands.Stabilization.StandardModel
