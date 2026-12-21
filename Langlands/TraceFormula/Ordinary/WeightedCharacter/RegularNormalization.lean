import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrection
import Mathlib.Analysis.Analytic.Constructions

/-! # Comparison of the two normalizations at regular parameters -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

/-- A rank-one factor evaluated relative to its value at the base point. -/
def relShift (f : ℝ → ℂ) (t : ℝ) : ℂ := (f 0)⁻¹ * f t

/-- The two factors are expressed in the same real coordinate on the imaginary axis. -/
def RegularFactors (f g μ : ℝ → ℂ) : Prop :=
  AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ f 0 ≠ 0 ∧ g 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝 0, μ t = (f t * g t)⁻¹

section Chambers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (A : Finset E) (f g μ : E → ℝ → ℂ)
    (c : Finset E → StrongDual ℝ a → ℂ)

/-- Divide the raw intertwining family by the full relative shift of `r`. -/
def rNormalize :=
  correct a A (fun α t => (relShift (f α) t)⁻¹) c

/-- Multiply the raw intertwining family by the half shift of the µ-functions. -/
def muNormalize :=
  correct a A (fun α t => relShift (μ α) (t / 2)) c

/-- The contragredient half shift, expressed in the coordinate of the original datum. -/
def dualMuNormalize :=
  correct a A (fun α t => relShift (μ α) (-(t / 2))) c

/-- Half shift of the opposite-parabolic factor `r_{Q|Q̄}`. The set `A` contains
one orientation of each root, chosen positive for the opposite of the base chamber. -/
def oppositeShift (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ A, relShift (if α ∈ S then f α else g α) (Λ (restrictedRoot a α) / 2)

/-- Half shift of the quotient of opposite factors on the roots changing sign. -/
def quotientNormalize :=
  correct a A (fun α t => relShift (f α) (t / 2) / relShift (g α) (t / 2))
    (rNormalize a A f c)

end Chambers

/-- The chamber comparisons in the proof of Arthur 1998, Lemma 2.1, and
the cancellation in the product with the contragredient at regular parameters. -/
def RegularNormalizationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R →
    ∀ f g μ : E → ℝ → ℂ, (∀ α ∈ A, RegularFactors (f α) (g α) (μ α)) →
    ∀ c : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a c →
      IsFamilyGerm R a (rNormalize a A f c) ∧
      IsFamilyGerm R a (muNormalize a A μ c) ∧
      IsFamilyGerm R a (oppositeShift a A f g) ∧
      (∃ z, HasWeight R a (muNormalize a A μ c) z ∧
        HasWeight R a (quotientNormalize a A f g c) z ∧
        HasWeight R a (familyMul a (oppositeShift a A f g) (rNormalize a A f c)) z) ∧
      (∀ d : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a d →
        ∀ z, HasWeight R a (familyMul a c d) z →
          HasWeight R a (familyMul a (muNormalize a A μ c) (dualMuNormalize a A μ d)) z)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
