import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrection
import Langlands.LinearAlgebra.GMFamilySplittingVertices
import Langlands.LinearAlgebra.GMFamilyCentreReduction

/-! # Levi operations on the weighted value of a chamber germ -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

section Values

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E)
    (c : Finset E → StrongDual ℝ a → ℂ)

/-- Value at zero by passage through regular parameters. Used when the limit exists. -/
def weight : ℂ :=
  limUnder (𝓝[{Λ | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0}] 0) (cM R a c)

/-- The relative value at `Q`, with denominators from the Levi component of `Q`. -/
def faceWeight (Q : Finset E) : ℂ :=
  weight (leviRoots R Q) a (fun S => c (Q ∪ S))

end Values

/-- Arthur's descent and alternate splitting identities at zero for smooth family germs.
The determinants and choices of sections are those of `GMFamilies`. -/
def LeviWeightsStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ c : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a c →
    (∀ z, HasWeight R a c z ↔ weight R a c = z) ∧
    (a = centralSpace R → weight R a c = c ∅ 0) ∧
    (∀ Q ∈ faces R a, HasWeight (leviRoots R Q) a (fun S => c (Q ∪ S))
      (faceWeight R a c Q)) ∧
    (∀ d : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a d →
      ∀ ξ ∈ a ⊓ (centralSpace R)ᗮ, RegularDisplacement R a ξ →
      HasWeight R a (familyMul a c d)
        (∑ L₁ ∈ leviSpaces R a, ∑ L₂ ∈ leviSpaces R a,
          (dCoeff R a L₁ L₂ : ℂ) * faceWeight R a c (splittingSection R ξ L₁ L₂).1 *
            faceWeight R a d (splittingSection R ξ L₁ L₂).2)) ∧
    (∀ b : Submodule ℝ E, IsLeviSpace R b → b ≤ a →
      ∀ ξ ∈ a ⊓ bᗮ, CentreReduction.IsGenericOffset R b (centralSpace R) a ξ →
      HasWeight R b (inducedFamily R b a c)
        (∑ L ∈ leviSpaces R a, (dDescent b (centralSpace R) a L : ℂ) *
          faceWeight R a c (descentSection R b (centralSpace R) ξ L)))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
