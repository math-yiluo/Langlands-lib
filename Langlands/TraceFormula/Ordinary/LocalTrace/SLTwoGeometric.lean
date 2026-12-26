import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTruncation
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Finprod

/-! # The geometric side of Arthur's local trace formula for `SL₂`

The terms of Arthur, *A local trace formula* (1991), Proposition 6.1, for `G = SL₂` over a field
`F` with an ultrametric absolute value: the maps `H_B` and `H_{B̄}` of the two Borel subgroups
containing the diagonal torus `M₀`, the characteristic function `σ_{M₀}` of (3.8), the weight
`v_{M₀}(x₁, x₂, T)` of §4 and its constant term `ṽ_{M₀}(x₁, x₂)` of (6.6), the Weyl
discriminant, the regular elliptic set, and the two terms `M = G` and `M = M₀` of the
expansion. -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory ComplexConjugate
open scoped Classical

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

section Heights

variable (F : Type u) [NormedField F] [IsUltrametricDist F]

/-- The norm `max (‖x i 0‖, ‖x i 1‖)` of the `i`-th row of `x`. -/
def rowNorm (x : SpecialLinearGroup (Fin 2) F) (i : Fin 2) : ℝ :=
  max ‖(x : Matrix (Fin 2) (Fin 2) F) i 0‖ ‖(x : Matrix (Fin 2) (Fin 2) F) i 1‖

/-- `H_B(x)` for the upper triangular Borel subgroup `B`: minus the logarithm of the norm of the
second row of `x` (see `heightUpper_iwasawa`). -/
def heightUpper (x : SpecialLinearGroup (Fin 2) F) : ℝ :=
  -Real.log (rowNorm F x 1)

/-- `H_{B̄}(x)` for the lower triangular Borel subgroup `B̄`: the logarithm of the norm of the
first row of `x` (see `heightLower_iwasawa`). -/
def heightLower (x : SpecialLinearGroup (Fin 2) F) : ℝ :=
  Real.log (rowNorm F x 0)

variable {F}

/-- Right multiplication by `SL₂(𝒪_F)` does not increase the norm of a row. -/
theorem rowNorm_mul_le (x : SpecialLinearGroup (Fin 2) F) {k : SpecialLinearGroup (Fin 2) F}
    (hk : k ∈ integral F) (i : Fin 2) : rowNorm F (x * k) i ≤ rowNorm F x i := by
  have h : ∀ j, ‖((x * k : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤
      rowNorm F x i := by
    intro j
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : ‖(x : Matrix (Fin 2) (Fin 2) F) i 0 * (k : Matrix (Fin 2) (Fin 2) F) 0 j‖ ≤
        rowNorm F x i := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hk 0 j)).trans (le_max_left _ _)
    have h1 : ‖(x : Matrix (Fin 2) (Fin 2) F) i 1 * (k : Matrix (Fin 2) (Fin 2) F) 1 j‖ ≤
        rowNorm F x i := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hk 1 j)).trans (le_max_right _ _)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h0 h1)
  exact max_le (h 0) (h 1)

/-- Right multiplication by `SL₂(𝒪_F)` preserves the norm of each row. -/
theorem rowNorm_mul (x : SpecialLinearGroup (Fin 2) F) {k : SpecialLinearGroup (Fin 2) F}
    (hk : k ∈ integral F) (i : Fin 2) : rowNorm F (x * k) i = rowNorm F x i := by
  refine le_antisymm (rowNorm_mul_le x hk i) ?_
  have h := rowNorm_mul_le (x * k) ((integral F).inv_mem hk) i
  rwa [mul_inv_cancel_right] at h

/-- For `x = n m k` with `n` upper triangular unipotent, `m = diag(a, a⁻¹)` and
`k ∈ SL₂(𝒪_F)`, `H_B(x) = H₀(m) = log ‖a‖`. -/
theorem heightUpper_iwasawa {n : SpecialLinearGroup (Fin 2) F}
    (hn₀ : (n : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (hn₁ : (n : Matrix (Fin 2) (Fin 2) F) 1 1 = 1)
    (m : diagonal F) {k : SpecialLinearGroup (Fin 2) F} (hk : k ∈ integral F) :
    heightUpper F (n * m * k) = height F m := by
  obtain ⟨hm₀, hm₁⟩ := m.2
  have hdet := (m : SpecialLinearGroup (Fin 2) F).2
  rw [Matrix.det_fin_two, hm₀, hm₁, mul_zero, sub_zero] at hdet
  have hrow : rowNorm F (n * m) 1 = ‖((m : SpecialLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 1 1‖ := by
    simp [rowNorm, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hn₀, hn₁,
      hm₀, hm₁]
  have h00 : ((m : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 :=
    left_ne_zero_of_mul_eq_one hdet
  have h11 : ((m : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 :=
    right_ne_zero_of_mul_eq_one hdet
  have hlog : Real.log ‖((m : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0‖ +
      Real.log ‖((m : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1‖ = 0 := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr h00) (norm_ne_zero_iff.mpr h11), ← norm_mul, hdet,
      norm_one, Real.log_one]
  rw [heightUpper, rowNorm_mul _ hk, hrow, height]
  linarith

/-- For `x = n m k` with `n` lower triangular unipotent, `m = diag(a, a⁻¹)` and
`k ∈ SL₂(𝒪_F)`, `H_{B̄}(x) = H₀(m) = log ‖a‖`. -/
theorem heightLower_iwasawa {n : SpecialLinearGroup (Fin 2) F}
    (hn₀ : (n : Matrix (Fin 2) (Fin 2) F) 0 0 = 1) (hn₁ : (n : Matrix (Fin 2) (Fin 2) F) 0 1 = 0)
    (m : diagonal F) {k : SpecialLinearGroup (Fin 2) F} (hk : k ∈ integral F) :
    heightLower F (n * m * k) = height F m := by
  obtain ⟨hm₀, hm₁⟩ := m.2
  have hrow : rowNorm F (n * m) 0 = ‖((m : SpecialLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 0 0‖ := by
    simp [rowNorm, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hn₀, hn₁,
      hm₀, hm₁]
  rw [heightLower, rowNorm_mul _ hk, hrow, height]

end Heights

section Weight

/-- Arthur's function (3.8) for `SL₂`, with `𝔞₀ = ℝ`, `Y_{B̄} = a`, `Y_B = b` and a regular point
`Λ > 0`: `σ(X) = φ^Λ_B(X - b) - φ^Λ_{B̄}(X - a)`, where `φ^Λ_B` is the characteristic function of
`(-∞, 0]` and `φ^Λ_{B̄}` that of `(-∞, 0)`. -/
def sigma (a b X : ℝ) : ℤ :=
  (if X ≤ b then 1 else 0) - (if X < a then 1 else 0)

/-- For a positive orthogonal set (`a ≤ b`), `σ` is the characteristic function of the convex
hull `[a, b]`. -/
theorem sigma_of_le {a b : ℝ} (h : a ≤ b) (X : ℝ) :
    sigma a b X = if a ≤ X ∧ X ≤ b then 1 else 0 := by
  unfold sigma
  by_cases h₁ : X ≤ b <;> by_cases h₂ : X < a
  · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_right (by rintro ⟨h₃, -⟩; linarith)]; norm_num
  · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_left ⟨not_lt.mp h₂, h₁⟩]; norm_num
  · exact absurd ((h₂.trans_le h).le) h₁
  · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (by rintro ⟨-, h₃⟩; exact h₁ h₃)]; norm_num

/-- For `b < a`, `σ` is minus the characteristic function of `(b, a)`. -/
theorem sigma_of_lt {a b : ℝ} (h : b < a) (X : ℝ) :
    sigma a b X = if b < X ∧ X < a then -1 else 0 := by
  unfold sigma
  by_cases h₁ : X ≤ b <;> by_cases h₂ : X < a
  · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_right (by rintro ⟨h₃, -⟩; linarith)]; norm_num
  · exact absurd (h₁.trans_lt h) h₂
  · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left ⟨not_le.mp h₁, h₂⟩]; norm_num
  · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (by rintro ⟨-, h₃⟩; exact h₂ h₃)]; norm_num

variable (F : Type u) [NormedField F] [IsUltrametricDist F]

/-- `Y_B(x₁, x₂, T) = T_B + H_B(x₁) - H_{B̄}(x₂)`, where `T_B = |T|` is the translate of `T` by
`W₀ = {±1}` in the closed chamber of `B`. -/
def pointUpper (x₁ x₂ : SpecialLinearGroup (Fin 2) F) (T : ℝ) : ℝ :=
  |T| + heightUpper F x₁ - heightLower F x₂

/-- `Y_{B̄}(x₁, x₂, T) = T_{B̄} + H_{B̄}(x₁) - H_B(x₂)`, where `T_{B̄} = -|T|` is the translate of
`T` by `W₀ = {±1}` in the closed chamber of `B̄`. -/
def pointLower (x₁ x₂ : SpecialLinearGroup (Fin 2) F) (T : ℝ) : ℝ :=
  -|T| + heightLower F x₁ - heightUpper F x₂

/-- The weight `v_{M₀}(x₁, x₂, T) = ∑_{X ∈ 𝔞_{M₀,F}} σ_{M₀}(X, Y_{M₀}(x₁, x₂, T))`: Arthur's
integral of `σ_{M₀}(H_{M₀}(a), Y_{M₀}(x₁, x₂, T))` over `a ∈ M₀(F)` when the kernel of `H_{M₀}`
has volume `1`. -/
def truncatedWeight (x₁ x₂ : SpecialLinearGroup (Fin 2) F) (T : ℝ) : ℂ :=
  ∑ᶠ X : lattice F, ((sigma (pointLower F x₁ x₂ T) (pointUpper F x₁ x₂ T) X : ℤ) : ℂ)

/-- The weight `ṽ_{M₀}(x₁, x₂)`: the constant term of `T ↦ v_{M₀}(x₁, x₂, T)` on the lattice
`𝔞_{M₀,F}` as `T → ∞` in the positive chamber (for `SL₂` the condition `δ |T| ≤ α(T)` with
`δ = 1` says `T ≥ 0`). -/
def constantWeight (x₁ x₂ : SpecialLinearGroup (Fin 2) F) : ℂ :=
  constantTerm (lattice F) (regionFilter (lattice F) root 1) fun T => truncatedWeight F x₁ x₂ T

end Weight

section Discriminant

variable (F : Type u) [NormedField F]

/-- The polynomial extension of the regular semisimple Weyl discriminant. For distinct
eigenvalues `λ, λ⁻¹` one has `det(1 - Ad(x))_{𝔤/𝔤_x} = (1 - λ²)(1 - λ⁻²) = 4 - tr(x)²`. -/
def discriminant (x : SpecialLinearGroup (Fin 2) F) : F :=
  4 - Matrix.trace (x : Matrix (Fin 2) (Fin 2) F) ^ 2

/-- The normalized absolute value `|a|_F`: the factor by which multiplication by `a ≠ 0` scales
an additive Haar measure on `F`, and `0` at `a = 0`. -/
def normalizedAbs [LocallyCompactSpace F] (a : F) : ℝ :=
  if h : a = 0 then 0 else (distribHaarChar F (Units.mk0 a h) : ℝ)

/-- The elements whose characteristic polynomial `X² - tr(x) X + 1` has no root in `F`.
For nonarchimedean local fields of characteristic zero these are the regular elliptic
elements and have compact centralizer. -/
def ellipticSet : Set (SpecialLinearGroup (Fin 2) F) :=
  {x | ∀ c : F, c ^ 2 - Matrix.trace (x : Matrix (Fin 2) (Fin 2) F) * c + 1 ≠ 0}

end Discriminant

section Integrals

variable (F : Type u) [NormedField F] [IsUltrametricDist F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]

/-- `dq` is the quotient of the Haar measure `dg` on `SL₂(F)` by the Haar measure `dt` on the
diagonal torus: `∫ φ dg = ∫_{SL₂(F)/M₀(F)} ∫_{M₀(F)} φ(x t) dt dq(x)` for integrable `φ`, the
variable `x` running through the chosen representatives of the cosets. -/
def IsWeilQuotient (dg : Measure (SpecialLinearGroup (Fin 2) F)) (dt : Measure (diagonal F))
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) : Prop :=
  ∀ φ : SpecialLinearGroup (Fin 2) F → ℂ, Integrable φ dg →
    ∫ x, φ x ∂dg = ∫ q, ∫ t, φ (q.out * t) ∂dt ∂dq

/-- The term `M = G` of the geometric expansion, written by the Weyl integration formula over
the regular elliptic set: `∫_{G_ell} f₁(x) ∫_{G} conj(f₂(y⁻¹ x y)) dy dx`. -/
def ellipticTerm (dg : Measure (SpecialLinearGroup (Fin 2) F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) : ℂ :=
  ∫ x in ellipticSet F, f₁ x * ∫ y, conj (f₂ (y⁻¹ * x * y)) ∂dg ∂dg

/-- The weighted orbital integral `J̃_{M₀}(γ, f)` of Proposition 6.1 for `f = f₁ × f̄₂` and
`γ ∈ M₀(F)`: `|D(γ)| ∫∫ f₁(x₁⁻¹ γ x₁) conj(f₂(x₂⁻¹ γ x₂)) ṽ_{M₀}(x₁, x₂) dx₁ dx₂` over
`x₁, x₂ ∈ M₀(F)\G(F)`, written with `xᵢ = yᵢ⁻¹` for `yᵢ` the chosen representatives of
`G(F)/M₀(F)`. -/
def weightedOrbital [LocallyCompactSpace F]
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) (γ : diagonal F) : ℂ :=
  (normalizedAbs F (discriminant F γ) : ℂ) *
    ∫ q₁, ∫ q₂, f₁ (q₁.out * γ * q₁.out⁻¹) * conj (f₂ (q₂.out * γ * q₂.out⁻¹)) *
      constantWeight F q₁.out⁻¹ q₂.out⁻¹ ∂dq ∂dq

/-- The right side of Proposition 6.1 for `SL₂`: the term `M = G` plus
`|W₀^{M₀}| |W₀^G|⁻¹ = 1/2` times the integral of `J̃_{M₀}(γ, f)` over `γ ∈ M₀(F)`. -/
def geometricSide [LocallyCompactSpace F] (dg : Measure (SpecialLinearGroup (Fin 2) F))
    (dt : Measure (diagonal F)) (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) : ℂ :=
  ellipticTerm F dg f₁ f₂ + (1 / 2 : ℂ) * ∫ γ, weightedOrbital F dq f₁ f₂ γ ∂dt

end Integrals

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
