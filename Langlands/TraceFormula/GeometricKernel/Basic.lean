import Langlands.Global.LeftCosetMeasure
import Mathlib.Analysis.Complex.Circle

/-! # The parabolic kernel in left coordinates and the modified geometric diagonal -/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula.GeometricKernel

open Global

variable {A : Type*} [Group A]

/-- The sum over `P(F)` in the chart `p ↦ p δ₀`. The set `s` selects the
rational elements, for example one class for semisimple conjugacy. -/
def rationalSum (P : Subgroup A) (θ : A ≃* A) (ω : A →* Circle)
    (f₁ : A → ℂ) (s : Set A) (x y n : A) : ℂ :=
  ∑' p : P, s.indicator (fun d => (ω y : ℂ) * f₁ (x⁻¹ * d * θ (n * y))) p.val

section Integrals

variable [MeasurableSpace A]

/-- Average over the full positive split centre, using left translation. -/
def centralAverage (Z : Subgroup A) (dz : Measure Z) (f : A → ℂ) (g : A) : ℂ :=
  ∫ z : Z, f (z.val * g) ∂dz

/-- Integrand on the rational radical quotient, evaluated at a representative. -/
def quotientSum (P N : Subgroup A) (Λ : Subgroup N) (θ : A ≃* A) (ω : A →* Circle)
    (f₁ : A → ℂ) (s : Set A) (x y : A) (q : LeftCosetSpace Λ) : ℂ :=
  rationalSum P θ ω f₁ s x y (q.out : N).val

/-- Labesse–Waldspurger's parabolic kernel, restricted to `s`. The full
kernel uses `s = Set.univ`. The measure `dq` has mass one in the application. -/
def parabolicKernel (P N : Subgroup A) (Λ : Subgroup N) (dq : Measure (LeftCosetSpace Λ))
    (θ : A ≃* A) (ω : A →* Circle) (f₁ : A → ℂ) (s : Set A) (x y : A) : ℂ :=
  ∫ q, quotientSum P N Λ θ ω f₁ s x y q ∂dq

/-- The ordinary kernel at trivial auxiliary character. -/
def ordinaryKernel (P N : Subgroup A) (Λ : Subgroup N) (dq : Measure (LeftCosetSpace Λ))
    (f₁ : A → ℂ) (x y : A) : ℂ :=
  parabolicKernel P N Λ dq (MulEquiv.refl A) 1 f₁ Set.univ x y

/-- The full Levi sum with radical on the left, as in §10.1. -/
def leviSum (M N : Subgroup A) (θ : A ≃* A) (ω : A →* Circle)
    (f₁ : A → ℂ) (x y : A) (n : N) : ℂ :=
  ∑' m : M, (ω y : ℂ) * f₁ (x⁻¹ * n.val⁻¹ * m.val * θ y)

/-- The unfolded expression using the Haar measure giving the lattice covolume one. -/
def leviKernel (M N : Subgroup A) (dn : Measure N) (θ : A ≃* A) (ω : A →* Circle)
    (f₁ : A → ℂ) (x y : A) : ℂ :=
  ∫ n, leviSum M N θ ω f₁ x y n ∂dn

end Integrals

/-- One parabolic's contribution before the sign. The cutoff includes the
truncation parameter and is evaluated at the same translate as both arguments. -/
def parabolicDiagonal (Γ P : Subgroup A) (cut : A → ℂ) (K : A → A → ℂ) (x : A) : ℂ :=
  ∑' c : LeftCosetSpace (P.subgroupOf Γ),
    let t := (c.out : Γ).val * x
    cut t * K t t

/-- The signed geometric diagonal, with `dim i = dim 𝔞_P̃^G̃`. -/
def modifiedDiagonal {ι : Type*} [Fintype ι] (Γ : Subgroup A) (P : ι → Subgroup A)
    (dim : ι → ℕ) (cut : ι → A → ℂ) (K : ι → A → A → ℂ) (x : A) : ℂ :=
  ∑ i, (-1 : ℂ) ^ dim i * parabolicDiagonal Γ (P i) (cut i) (K i) x

end Langlands.TraceFormula.GeometricKernel
