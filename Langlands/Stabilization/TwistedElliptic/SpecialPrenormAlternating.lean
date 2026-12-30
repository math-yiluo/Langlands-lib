import Langlands.Stabilization.TwistedElliptic.SpecialPrenormUpper
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormUnitaryForm
import Langlands.GroupScheme.Rational.MaximalTorusParameterExistenceProof

/-! # Quasi-splitness for the alternating form -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme GroupScheme.GaloisPointComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℝ
local notation "M" => Matrix (Fin 4) (Fin 4) K
local notation "V" => model K

private theorem upper_conjugate (X : M) (h : ∀ i j, j < i → X i j = 0) :
    ∀ i j, j < i → (J * Xᵀ * -J) i j = 0 := by
  intro i j hij
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) |
    (simp [J]; apply h; decide)

private theorem upper_image (σ : Gal ℝ) (x y : rationalPoints V)
    (hy : coord y * J * ((coord x).map σ)ᵀ = J)
    (hx : ∀ i j, j < i → coord x⁻¹ i j = 0) :
    ∀ i j, j < i → coord y i j = 0 := by
  have hi : ((coord x).map σ)ᵀ * ((coord x⁻¹).map σ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have he : (coord x⁻¹).map σ * (coord x).map σ = 1 := by
      change σ.toRingHom.mapMatrix (coord x⁻¹) * σ.toRingHom.mapMatrix (coord x) = 1
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rw [he, transpose_one]
  have he := congrArg (fun W : M => W * ((coord x⁻¹).map σ)ᵀ * -J) hy
  rw [mul_assoc (coord y * J), hi, mul_one, mul_assoc (coord y), J_mul_neg, mul_one] at he
  rw [he]
  exact upper_conjugate _ fun i j hij => by rw [Matrix.map_apply, hx i j hij, map_zero]

theorem quasiSplit_alternating (σ : Gal ℝ) (hall : ∀ τ : Gal ℝ, τ = 1 ∨ τ = σ)
    {H : GroupScheme (Spec (CommRingCat.of ℝ))} (hH : IsConnectedReductive H)
    (e : overClosure H ≅ V) (he : ∀ x, coord (rationalPoints.map e.hom
      (rationalConjugate ℝ K H σ x)) * J * ((coord (rationalPoints.map e.hom x)).map σ)ᵀ = J) :
    IsQuasiSplit H := by
  obtain ⟨B, b, hb, hm⟩ := upper_borel K
  apply quasiSplit_of_points hH (hb.comp_iso e.symm)
  intro τ x hx
  rcases hall τ with rfl | rfl
  · rwa [rationalConjugate_one]
  rw [MaximalTorusParameterExistence.mem_range_comp_iso_iff b e.symm] at hx ⊢
  change rationalPoints.map e.hom x ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 _)) at hx
  apply (hm _).mpr
  exact upper_image _ _ _ (he x) ((hm _).mp (Subgroup.inv_mem _ hx))

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
