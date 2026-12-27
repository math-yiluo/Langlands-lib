import Langlands.Stabilization.StandardModel.MatrixDualEquations
import Langlands.GroupScheme.Rational.RationalPolynomialVanishing
import Langlands.GroupScheme.Lie.TangentSemisimplicity
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension

/-! # The differential identifies the Lie kernel with the polynomial tangent space -/
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.StandardModel.MatrixDual
open Elliptic.DualModelConstruction Endoscopy.Parameter

variable {n : ℕ} {H : Subgroup (ComplexGL n)}
  {G : GroupScheme (Spec (CommRingCat.of ℂ))} (ρ : MatrixRepresentation G (Fin n))

theorem tangent (hG : IsConnectedReductive G) (hρ : ρ.rationalMatrix.range = H)
    (x : lieKernel G ℂ) : Tangent H (ρ.tangentMatrix ℂ x) := by
  intro p hp
  let f (ij : Fin n × Fin n) := GeneralLinear.Coordinate.entry ij.1 ij.2
  have hall (z : G.affinePoints (CommAlgCat.of ℂ ℂ)) :
      eval (GeneralLinear.values (ρ.affineMatrix (CommAlgCat.of ℂ ℂ) z)) (rename f p) = 0 := by
    obtain ⟨y,rfl⟩ := (rationalPointEquiv ℂ G.X).surjective z
    rw [← Langlands.Plancherel.rationalMatrix_eq_affineMatrix,eval_rename]
    exact hp _ (hρ.le ⟨y,rfl⟩)
  have h := ρ.eval_eq_zero_of_rational hG (rename f p) hall (DualNumber ℂ) x.val
  rw [MatrixRepresentation.affineMatrix_eq_matrixUnit,aeval_rename] at h
  change aeval (entries (unit (ρ.tangentMatrix ℂ x))) p = 0 at h
  rw [eval_unit] at h
  exact (snd_aeval_eps _).symm.trans (congrArg TrivSqZeroExt.snd h)

theorem range [IsClosedImmersion ρ.hom.hom.left] [Mono ρ.hom.hom]
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (hρ : ρ.rationalMatrix.range = H) :
    Set.range (ρ.kernelDifferential ℂ) = {Y | Tangent H Y} := by
  ext Y
  constructor
  · rintro ⟨x,rfl⟩
    exact tangent ρ hG hρ x.toMul
  · exact lift_kernel ρ hρ

theorem injective [IsAffineHom G.X.hom] [h : Mono ρ.hom.hom] :
    Function.Injective (ρ.kernelDifferential ℂ) := by
  intro x y hxy
  exact Additive.toMul.injective (ρ.tangentMatrix_injective h ℂ hxy)

end Langlands.Stabilization.StandardModel.MatrixDual
