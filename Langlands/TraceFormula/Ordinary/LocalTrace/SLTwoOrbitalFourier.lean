import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalL2
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoOrbitalTransform

/-! # Fourier expansion of the split orbital term in the SL₂ kernel distribution -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "P" => (PontryaginDual (normOne F) × (Unit → Circle))

theorem center_le_diagonal : Subgroup.center G ≤ diagonal F := by
  intro z hz
  obtain ⟨r, _, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  change z.val 0 1 = 0 ∧ z.val 1 0 = 0
  simp [← he, Matrix.scalar_apply]

/-- Inclusion of scalar determinant-one matrices in the diagonal torus. -/
def centerDiagonal : Subgroup.center G →* diagonal F := Subgroup.inclusion center_le_diagonal

private theorem discriminant_center (z : Subgroup.center G) (t : diagonal F) :
    discriminant F (centerDiagonal z * t).val = discriminant F t.val := by
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp z.property
  rw [Fintype.card_fin] at hr
  have hh : eigenGap (centerDiagonal z * t) = r * eigenGap t := by
    change (z.val * t.val).val 0 0 - (z.val * t.val).val 1 1 = _
    simp [← he, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar_apply, eigenGap, mul_sub]
  rw [discriminant_eq_neg_gap_sq, discriminant_eq_neg_gap_sq, hh, mul_pow, hr, one_mul]

variable [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
  {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}

omit [IsUltrametricDist F] [BorelSpace G] in
theorem singleOrbital_center {f : G → ℂ} (hf : IsEquivariant (Subgroup.center G) ζ f)
    (w : Q → ℝ) (z : Subgroup.center G) (t : diagonal F) :
    singleOrbital dq w f (centerDiagonal z * t) = (ζ z : ℂ)⁻¹ * singleOrbital dq w f t := by
  have h (q : Q) : splitConjugacy (centerDiagonal z * t,q) = z.val * splitConjugacy (t,q) := by
    change q.out * (z.val * t.val) * q.out⁻¹ = z.val * (q.out * t.val * q.out⁻¹)
    rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property q.out]
    simp only [mul_assoc]
  simp only [singleOrbital, discriminant_center, h, hf z, mul_assoc, integral_const_mul]
  ring

namespace Uniformizer

variable (π : Uniformizer F)

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
theorem twist_center (χ : PontryaginDual (normOne F)) (a : Unit → Circle)
    (z : Subgroup.center G) :
    π.twist χ a (centerDiagonal z) = χ (π.diagonalSplit.symm (centerDiagonal z)).2 := by
  have hn : ‖(centerDiagonal z).val.val 0 0‖ = 1 := by
    obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp z.property
    change ‖z.val.val 0 0‖ = 1
    rw [← he, scalar_apply, Matrix.diagonal_apply_eq]
    have h := congrArg norm hr
    simp only [Fintype.card_fin, norm_pow, norm_one] at h
    nlinarith [norm_nonneg r]
  obtain ⟨n,u,h⟩ := π.point_surjective (centerDiagonal z)
  rw [← h] at hn ⊢
  obtain rfl := (π.norm_point_eq_one n u).mp hn
  rw [π.twist_point, point, ContinuousMulEquiv.symm_apply_apply]
  simp

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

/-- Fourier coefficient of a single normalized orbital integral, with weight `w`. -/
def orbitalFourier (w : Q → ℝ) (f : G → ℂ) (p : P) : ℂ :=
  π.diagonalFourier dt (singleOrbital dq w f) p

theorem orbitalFourier_center {f : G → ℂ} (hf : IsEquivariant (Subgroup.center G) ζ f)
    (w : Q → ℝ) (p : P) (h : π.orbitalFourier dq dt w f p ≠ 0) (z : Subgroup.center G) :
    p.1 (π.diagonalSplit.symm (centerDiagonal z)).2 = ζ z := by
  let χ := π.twist p.1 p.2
  let b := π.orbitalFourier dq dt w f p
  have he : (ζ z : ℂ)⁻¹ * (χ (centerDiagonal z) : ℂ) * b = b := by
    unfold b orbitalFourier diagonalFourier
    conv_rhs => rw [← integral_mul_left_eq_self _ (centerDiagonal z)]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [singleOrbital_center dq hf, map_mul, Circle.coe_mul]
    unfold χ
    ring
  have ha : (ζ z : ℂ)⁻¹ * (χ (centerDiagonal z) : ℂ) = 1 :=
    mul_right_cancel₀ h (he.trans (one_mul b).symm)
  rw [← π.twist_center p.1 p.2 z]
  exact Subtype.ext ((inv_mul_eq_one₀ (Circle.coe_ne_zero (ζ z))).mp ha).symm

/-- The two Fourier pairings from placing the scaled width on each factor in turn. -/
def splitFourierDensity (f g : G → ℂ) (p : P) : ℂ :=
  π.orbitalFourier dq dt π.scaledWidth f p * conj (π.orbitalFourier dq dt 1 g p) +
    π.orbitalFourier dq dt 1 f p * conj (π.orbitalFourier dq dt π.scaledWidth g p)

theorem splitFourierDensity_center (f g : π.SphericalSchwartz ζ) (p : P)
    (h : π.splitFourierDensity dq dt f g p ≠ 0) (z : Subgroup.center G) :
    p.1 (π.diagonalSplit.symm (centerDiagonal z)).2 = ζ z := by
  by_contra hz
  have he (w : Q → ℝ) : π.orbitalFourier dq dt w f p = 0 :=
    by_contra fun h' => hz (π.orbitalFourier_center dq dt f.isEquivariant w p h' z)
  exact h (by simp [splitFourierDensity, he])

variable (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq)
  [MeasurableSpace (PontryaginDual (normOne F) × (Unit → Circle))]
  [BorelSpace (PontryaginDual (normOne F) × (Unit → Circle))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

local notation "dχ" => LatticeTorus.orbitMeasure (PontryaginDual (normOne F)) ν

include ht hw in
theorem orbitalFourier_pair (f g : π.SphericalSchwartz ζ) {u w : Q → ℝ}
    (hu : Continuous u) (hw' : Continuous w)
    (bu : ∀ q, |u q| ≤ 1 + π.scaledWidth q) (bw : ∀ q, |w q| ≤ 1 + π.scaledWidth q) :
    Integrable (fun p => π.orbitalFourier dq dt u f p * conj (π.orbitalFourier dq dt w g p)) dχ ∧
    (∫ p, π.orbitalFourier dq dt u f p * conj (π.orbitalFourier dq dt w g p) ∂dχ) =
      ∫ t, singleOrbital dq u f t * conj (singleOrbital dq w g t) ∂dt := by
  have h := π.integral_diagonalFourier_pair dt ht ν
    (π.integrable_singleOrbital dg dt ht dq hw hu bu (π.sphericalEquiv f))
    (π.integrable_singleOrbital dg dt ht dq hw hw' bw (π.sphericalEquiv g))
    (π.memLp_weighted_singleOrbital dg dt ht dq hw hu bu (.inr rfl) (π.sphericalEquiv f))
    (π.memLp_weighted_singleOrbital dg dt ht dq hw hw' bw (.inr rfl) (π.sphericalEquiv g))
  rw [show (π.sphericalEquiv f : G → ℂ) = f from funext (π.sphericalEquiv_apply f),
    show (π.sphericalEquiv g : G → ℂ) = g from funext (π.sphericalEquiv_apply g)] at h
  exact h

include ht hw in
/-- The kernel distribution is the elliptic term minus half of the absolutely
convergent Fourier integral of the split density. -/
theorem kernelDistribution_fourier (f g : π.SphericalSchwartz ζ) :
    Integrable (π.splitFourierDensity dq dt f g) dχ ∧
    π.kernelDistribution dg (π.sphericalTensor f g) =
      ellipticTerm F dg f g - (1 / 2 : ℂ) * ∫ p, π.splitFourierDensity dq dt f g p ∂dχ := by
  have ho (q : Q) : |(1 : Q → ℝ) q| ≤ 1 + π.scaledWidth q := by
    rw [Pi.one_apply, abs_one]
    exact le_add_of_nonneg_right (π.scaledWidth_nonneg q)
  have hs (q : Q) : |π.scaledWidth q| ≤ 1 + π.scaledWidth q := by
    rw [abs_of_nonneg (π.scaledWidth_nonneg q)]
    exact le_add_of_nonneg_left zero_le_one
  have hl := π.orbitalFourier_pair dq dt dg ht hw ν f g (w := 1)
    π.continuous_scaledWidth continuous_const hs ho
  have hr := π.orbitalFourier_pair dq dt dg ht hw ν f g (u := 1)
    continuous_const π.continuous_scaledWidth ho hs
  refine ⟨hl.1.add hr.1, ?_⟩
  simp only [splitFourierDensity, integral_add hl.1 hr.1, hl.2, hr.2,
    π.kernelDistribution_pairings dg dt ht dq hw]

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
