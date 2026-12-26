import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGeometric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The local trace formula for `SL₂` with the volume weight

The terms of Arthur, *A local trace formula* (1991), (12.1), (12.2) and (12.9), for `G = SL₂`
over a field `F` with an ultrametric absolute value: the weight `v_{M₀}(x₁, x₂)`, the volume of the
convex hull of the points `-H_P(x₂) + H_{P̄}(x₁)`, the weighted orbital integral `J_{M₀}(γ, f)`,
the geometric side `∑_M |W₀^M| |W₀^G|⁻¹ (-1)^{dim(A_M/A_G)} ∫ J_M(γ, f) dγ`, and the distribution
obtained from the truncated distribution `J̃(f)` by removing the term of (12.13) that comes from
the proper parabolic subgroups. -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory ComplexConjugate

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

section Weight

variable (F : Type u) [NormedField F] [IsUltrametricDist F]

/-- The weight `v_{M₀}(x₁, x₂)` of (12.1): the volume, for the measure `μa` on `𝔞₀ = ℝ`, of the
convex hull of the two points `-H_B(x₂) + H_{B̄}(x₁)` and `-H_{B̄}(x₂) + H_B(x₁)`. -/
def volumeWeight (μa : Measure ℝ) (x₁ x₂ : SpecialLinearGroup (Fin 2) F) : ℝ :=
  (μa (Set.uIcc (heightLower F x₁ - heightUpper F x₂) (heightUpper F x₁ - heightLower F x₂))).toReal

variable {F}

/-- `H_B(x) ≤ H_{B̄}(x)`: the product of the norms of the two rows of `x` is at least
`‖det x‖ = 1`. -/
theorem heightUpper_le_heightLower (x : SpecialLinearGroup (Fin 2) F) :
    heightUpper F x ≤ heightLower F x := by
  have hdet : (1 : ℝ) ≤ rowNorm F x 0 * rowNorm F x 1 := by
    have h1 : ‖(x : Matrix (Fin 2) (Fin 2) F) 0 0 * (x : Matrix (Fin 2) (Fin 2) F) 1 1 +
        -((x : Matrix (Fin 2) (Fin 2) F) 0 1 * (x : Matrix (Fin 2) (Fin 2) F) 1 0)‖ = 1 := by
      rw [← sub_eq_add_neg, ← Matrix.det_fin_two, SpecialLinearGroup.det_coe, norm_one]
    have hA : ‖(x : Matrix (Fin 2) (Fin 2) F) 0 0 * (x : Matrix (Fin 2) (Fin 2) F) 1 1‖ ≤
        rowNorm F x 0 * rowNorm F x 1 := by
      rw [norm_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_left _ _))
    have hB : ‖-((x : Matrix (Fin 2) (Fin 2) F) 0 1 * (x : Matrix (Fin 2) (Fin 2) F) 1 0)‖ ≤
        rowNorm F x 0 * rowNorm F x 1 := by
      rw [norm_neg, norm_mul]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_left _ _))
    rw [← h1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA hB)
  have h0 : 0 < rowNorm F x 0 := by
    by_contra h
    have : rowNorm F x 0 = 0 :=
      le_antisymm (not_lt.mp h) ((norm_nonneg _).trans (le_max_left _ _))
    rw [this, zero_mul] at hdet
    exact absurd hdet (by norm_num)
  have h1 : 0 < rowNorm F x 1 := by
    by_contra h
    have : rowNorm F x 1 = 0 :=
      le_antisymm (not_lt.mp h) ((norm_nonneg _).trans (le_max_left _ _))
    rw [this, mul_zero] at hdet
    exact absurd hdet (by norm_num)
  have hlog : 0 ≤ Real.log (rowNorm F x 0 * rowNorm F x 1) := Real.log_nonneg hdet
  rw [Real.log_mul h0.ne' h1.ne'] at hlog
  unfold heightUpper heightLower
  linarith

/-- For the measure `c • λ` on `𝔞₀ = ℝ`, `λ` the Lebesgue measure and `c ≥ 0`, the weight is `c`
times `(H_{B̄}(x₁) - H_B(x₁)) + (H_{B̄}(x₂) - H_B(x₂))`, a nonnegative number. -/
theorem volumeWeight_smul_volume {c : ℝ} (hc : 0 ≤ c) (x₁ x₂ : SpecialLinearGroup (Fin 2) F) :
    volumeWeight F (ENNReal.ofReal c • volume) x₁ x₂ =
      c * ((heightLower F x₁ - heightUpper F x₁) + (heightLower F x₂ - heightUpper F x₂)) := by
  have h₁ := heightUpper_le_heightLower x₁
  have h₂ := heightUpper_le_heightLower x₂
  unfold volumeWeight
  rw [Measure.smul_apply, Real.volume_interval, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1
  rw [abs_of_nonpos (by linarith)]
  ring

end Weight

section Integrals

variable (F : Type u) [NormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]

/-- The product `|D(γ)| ∫∫ f₁(x₁⁻¹ γ x₁) conj(f₂(x₂⁻¹ γ x₂)) dx₁ dx₂` of the orbital integrals of
`f₁` and `f̄₂` at `γ ∈ M₀(F)`, over `x₁, x₂ ∈ M₀(F)\G(F)`, written with `xᵢ = yᵢ⁻¹` for `yᵢ` the
chosen representatives of `G(F)/M₀(F)`: the weighted orbital integral of `f₁ × f̄₂` for the weight
`1`. -/
def orbitalProduct (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) (γ : diagonal F) : ℂ :=
  (normalizedAbs F (discriminant F γ) : ℂ) *
    ∫ q₁, ∫ q₂, f₁ (q₁.out * γ * q₁.out⁻¹) * conj (f₂ (q₂.out * γ * q₂.out⁻¹)) ∂dq ∂dq

/-- The weighted orbital integral `J_{M₀}(γ, f)` of (12.2) for `f = f₁ × f̄₂` and `γ ∈ M₀(F)`:
`|D(γ)| ∫∫ f₁(x₁⁻¹ γ x₁) conj(f₂(x₂⁻¹ γ x₂)) v_{M₀}(x₁, x₂) dx₁ dx₂` over `x₁, x₂ ∈ M₀(F)\G(F)`,
written with `xᵢ = yᵢ⁻¹` for `yᵢ` the chosen representatives of `G(F)/M₀(F)`. -/
def volumeOrbital (μa : Measure ℝ) (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) (γ : diagonal F) : ℂ :=
  (normalizedAbs F (discriminant F γ) : ℂ) *
    ∫ q₁, ∫ q₂, f₁ (q₁.out * γ * q₁.out⁻¹) * conj (f₂ (q₂.out * γ * q₂.out⁻¹)) *
      (volumeWeight F μa q₁.out⁻¹ q₂.out⁻¹ : ℂ) ∂dq ∂dq

/-- The geometric side (12.9) for `SL₂`: the term `M = G` minus
`|W₀^{M₀}| |W₀^G|⁻¹ = 1/2` times the integral of `J_{M₀}(γ, f)` over `γ ∈ M₀(F)`, the sign being
`(-1)^{dim(A_{M₀}/A_G)} = -1`. -/
def volumeGeometricSide (μa : Measure ℝ) (dg : Measure (SpecialLinearGroup (Fin 2) F))
    (dt : Measure (diagonal F)) (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) : ℂ :=
  ellipticTerm F dg f₁ f₂ - (1 / 2 : ℂ) * ∫ γ, volumeOrbital F μa dq f₁ f₂ γ ∂dt

/-- The distribution `J(f₁ × f̄₂)` of the local trace formula for `SL₂`: the truncated distribution
`J̃(f₁ × f̄₂)` of `localDistribution`, for the centre `Z = {±1}` and the image `ν` of `dg` on
`SL₂(F)/Z`, minus one half of the integral over `γ ∈ M₀(F)` of `orbitalProduct`, the contribution
of the two Borel subgroups to (12.13). -/
def volumeDistribution (dg: Measure (SpecialLinearGroup (Fin 2) F)) (dt : Measure (diagonal F))
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (δ : ℝ)
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) : ℂ :=
  let ν : Measure (SpecialLinearGroup (Fin 2) F ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) F)) :=
    dg.map QuotientGroup.mk
  localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂ -
    (1 / 2 : ℂ) * ∫ γ, orbitalProduct F dq f₁ f₂ γ ∂dt

end Integrals

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
