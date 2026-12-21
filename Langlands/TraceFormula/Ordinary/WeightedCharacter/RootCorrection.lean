import Langlands.LinearAlgebra.GMFamilies
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Scalar corrections to the local weighted limit

Arthur, *Canonical normalization of weighted characters and a transfer conjecture*,
§2, pp. 5–7. We isolate the first-order property used in Lemma 2.1 and the paired
version relevant to *A stable trace formula III*, §6, p. 76. -/

noncomputable section

open Filter Langlands.GMFamily Classical
open scoped Topology

universe u

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

section Family

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family defined near the origin, specified by a smooth representative on the whole
imaginary dual. Only the values in the chambers near zero enter. -/
def IsFamilyGerm (R : Finset E) (a : Submodule ℝ E) (c : Finset E → StrongDual ℝ a → ℂ) : Prop :=
  ∃ d, IsFamily R a d ∧ ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, c S Λ = d S Λ

/-- The weighted value at zero is taken through the simultaneous domain of the fractions. -/
def HasWeight (R : Finset E) (a : Submodule ℝ E) (c : Finset E → StrongDual ℝ a → ℂ)
    (z : ℂ) : Prop :=
  Tendsto (cM R a c) (𝓝[{Λ | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0}] 0) (𝓝 z)

/-- Multiply in chamber `S` by precisely the scalar factors indexed by `s ∩ S`.
The argument is real in imaginary-dual coordinates. -/
def correct (a : Submodule ℝ E) (s : Finset E) (g : E → ℝ → ℂ)
    (c : Finset E → StrongDual ℝ a → ℂ) (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  (∏ α ∈ s, if α ∈ S then g α (Λ (restrictedRoot a α)) else 1) * c S Λ

end Family

/-- The full and half shifts in the correction `c_α` of Arthur 1998, p. 7. -/
def halfCorrection (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((f 0)⁻¹ * f t)⁻¹ * ((f 0)⁻¹ * f (t / 2)) ^ 2

/-- The two half shifts of a common rank-one µ-factor on dual data. -/
def pairedCorrection (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((f 0)⁻¹ * f (t / 2)) * ((f 0)⁻¹ * f (-(t / 2)))

/-- A root product with constant first jet `1` preserves the weighted limit, including
both the change-of-normalization and contragredient corrections at regular base points. -/
def RootCorrectionStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ c : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a c →
      (∃! z, HasWeight R a c z) ∧
      ∀ z, HasWeight R a c z → ∀ s : Finset E, s ⊆ R →
        (∀ g : E → ℝ → ℂ, (∀ α ∈ s, g α 0 = 1 ∧ HasDerivAt (g α) 0 0) →
          HasWeight R a (correct a s g c) z) ∧
        (∀ f : E → ℝ → ℂ, (∀ α ∈ s, f α 0 ≠ 0 ∧ DifferentiableAt ℝ (f α) 0) →
          HasWeight R a (correct a s (fun α => halfCorrection (f α)) c) z ∧
          HasWeight R a (correct a s (fun α => pairedCorrection (f α)) c) z)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
