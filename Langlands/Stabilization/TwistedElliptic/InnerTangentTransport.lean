import Langlands.Stabilization.TwistedElliptic.InnerMatchedAlgebra
import Langlands.GroupScheme.Lie.UnipotentTangent
import Langlands.GroupScheme.MatrixRepresentation.Pullback
import Langlands.GroupScheme.MatrixRepresentationDifferentialConjugation
import Langlands.Ngo.CameralSectionPoints

/-! # Transport of the tangent matrices of a matched pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme GeneralLinear.DualNumber

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} {E : Type u} [CommRing E]

theorem conjugate_matrixUnit (g : GL (Fin n) (DualNumber E)) (X : Matrix (Fin n) (Fin n) E) :
    let a := matrixReduction (Fin n) E g
    g * matrixUnit X * g⁻¹ = matrixUnit (a.val * X * (a⁻¹).val) := by
  intro a
  let b := Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom E E) a
  have hb : matrixReduction (Fin n) E b = a := by
    apply Units.ext
    ext i j
    rfl
  let c : MatrixKernel (Fin n) E := ⟨b⁻¹ * g, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hb]
    exact inv_mul_cancel a⟩
  have hc : c.val * matrixUnit X = matrixUnit X * c.val := by
    calc
      _ = matrixUnit (coefficients c.val) * matrixUnit X := by rw [matrixUnit_coefficients]
      _ = matrixUnit X * matrixUnit (coefficients c.val) := by
        rw [← matrixUnit_add, add_comm, matrixUnit_add]
      _ = _ := by rw [matrixUnit_coefficients]
  change b⁻¹ * g * matrixUnit X = matrixUnit X * (b⁻¹ * g) at hc
  rw [matrixUnit_conjugate]
  change g * matrixUnit X * g⁻¹ = b * matrixUnit X * b⁻¹
  calc
    _ = b * (b⁻¹ * g * matrixUnit X) * g⁻¹ := by group
    _ = _ := by rw [hc]; group

variable {F K : Type u} [Field F] [CommRing K] [Algebra F K]
  {B H I : GroupScheme (Spec (CommRingCat.of F))}
  {J : GroupScheme (Spec (CommRingCat.of K))}

local notation "b" => algebraBaseMap F K
local notation "L" => AlgebraicClosure F

/-- The point of the ground-field ambient group induced by a homomorphism
over the intermediate ring, evaluated over a further algebra. -/
def ambientPoint (i : J ⟶ (GroupScheme.baseChange b).obj B)
    (S : Type u) [CommRing S] [Algebra F S] [Algebra K S] [IsScalarTower F K S] :
    Lie.AffinePoints J S →* Lie.AffinePoints B S :=
  Langlands.Ngo.Cameral.ambientPoint S i

variable [Algebra F E] [Algebra K E] [IsScalarTower F K E]

theorem ambientPoint_matrix (i : J ⟶ (GroupScheme.baseChange b).obj B)
    (ρ : MatrixRepresentation B (Fin n)) (x : Lie.AffinePoints J E) :
    ρ.affineMatrix (CommAlgCat.of F E) (ambientPoint i E x) =
      ((ρ.pullAlong b).restrict i).affineMatrix (CommAlgCat.of K E) x := by
  rw [MatrixRepresentation.affineMatrix_restrict, MatrixRepresentation.affineMatrix_pullAlong]
  rfl

variable [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]

theorem intertwine_tangent (hB : IsConnectedReductive B)
    (e : overClosure B ≅ overClosure H) (ρ : MatrixRepresentation B (Fin n))
    (τ : MatrixRepresentation H (Fin n)) (A : (Matrix (Fin n) (Fin n) L)ˣ)
    (hA : ∀ x : Geom B, A * ρ.affineMatrix (CommAlgCat.of F L) x * A⁻¹ =
      τ.affineMatrix (CommAlgCat.of F L) (geomIso e x))
    (i : J ⟶ (GroupScheme.baseChange b).obj B) (j : I ⟶ H)
    (z : Lie.AffinePoints H (DualNumber E)) :
    ∃ C : (Matrix (Fin n) (Fin n) E)ˣ, ∀ (X : lieKernel J E) (Y : lieKernel I E),
      z * transport e (DualNumber E) (ambientPoint i (DualNumber E) X.val) * z⁻¹ =
        I.affinePointsTarget j (CommAlgCat.of F (DualNumber E)) Y.val →
      C.val * ((ρ.pullAlong b).restrict i).tangentMatrix E X * (C⁻¹).val =
        (τ.restrict j).tangentMatrix E Y := by
  obtain ⟨D, hD⟩ := intertwine_algebra hB e ρ τ A hA (DualNumber E)
  let Z := τ.affineMatrix (CommAlgCat.of F (DualNumber E)) z
  refine ⟨matrixReduction (Fin n) E (Z * D), ?_⟩
  intro X Y h
  have ht := congrArg (τ.affineMatrix (CommAlgCat.of F (DualNumber E))) h
  rw [map_mul, map_mul, map_inv, ← hD, ambientPoint_matrix,
    GroupScheme.affinePointsTarget_apply, ← MatrixRepresentation.affineMatrix_restrict,
    MatrixRepresentation.affineMatrix_lieKernel, MatrixRepresentation.affineMatrix_lieKernel] at ht
  have hh : Z * D * matrixUnit (((ρ.pullAlong b).restrict i).tangentMatrix E X) * (Z * D)⁻¹ =
      matrixUnit ((τ.restrict j).tangentMatrix E Y) := by
    simp only [mul_inv_rev, mul_assoc, Z] at ht ⊢
    exact ht
  rw [conjugate_matrixUnit] at hh
  simpa only [coefficients_matrixUnit] using congrArg coefficients hh

end Langlands.Stabilization.TwistedElliptic.GeometricTransport
