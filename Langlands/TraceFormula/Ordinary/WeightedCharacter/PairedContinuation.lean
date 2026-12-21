import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisContinuation

/-! # The common weighted limit on two copies at opposite base parameters -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

namespace Paired

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (A : Finset E) (r s r' s' : E → ℂ → ℂ)
    (T U : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ)

/-- Both tuples of factors are regular at their respective base points. -/
def regular : Set (StrongDual ℝ a) :=
  {x | x ∈ regularAxis a A r s ∧ -x ∈ regularAxis a A r' s'}

/-- The inverse product of the two rank-one factors on one shifted line. -/
def muLine (x : StrongDual ℝ a) (α : E) (t : ℝ) :=
  (onRootLine a r x α t * onRootLine a s x α t)⁻¹

/-- The rank-one µ-functions agree in opposite twist coordinates at regular points. -/
def CommonMu : Prop := ∀ x ∈ regular a A r s r' s', ∀ α ∈ A,
  ∀ᶠ t in 𝓝 (0 : ℝ), muLine a r' s' (-x) α t = muLine a r s x α (-t)

/-- Recover the raw chambers on the regular set. -/
def raw (x : StrongDual ℝ a) :=
  correct a A (fun α => relShift (onRootLine a r x α)) (T x)

/-- Opposite twists of the base parameters, with the same displacement on both copies. -/
def diagonal (x : StrongDual ℝ a) := familyMul a (T x) (U (-x))

end Paired

open Paired in
/-- Scalar cancellation and continuation underlying the diagonal pair in STF III §6. -/
def PairedContinuationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s r' s' : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    (∀ α ∈ A, IsOppositePair (r' α) (s' α)) → CommonMu a A r s r' s' →
    ∀ T U : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ,
    AnalyticChambers R a T → AnalyticChambers R a U →
    let F := canonicalFamily a A r s T
    let G := canonicalFamily a A r' s' U
    let W := fun x => weight R a (diagonal a F G x)
    let D := diagonal a (raw a A r T) (raw a A r' U)
    let M := diagonal a (regularMuFamily a A r s T) (regularMuFamily a A r' s' U)
    Dense (regular a A r s r' s') ∧
    (∀ x, HasWeight R a (diagonal a F G x) (W x)) ∧ AnalyticOnNhd ℝ W Set.univ ∧
    (∀ x ∈ regular a A r s r' s', HasWeight R a (D x) (W x) ∧ HasWeight R a (M x) (W x)) ∧
    (∀ z : StrongDual ℝ a → ℂ, Continuous z →
      (∀ x ∈ regular a A r s r' s', HasWeight R a (D x) (z x)) → z = W) ∧
    (∀ x, ∀ ξ ∈ a ⊓ (centralSpace R)ᗮ, RegularDisplacement R a ξ →
      W x = ∑ L₁ ∈ leviSpaces R a, ∑ L₂ ∈ leviSpaces R a,
        (dCoeff R a L₁ L₂ : ℂ) * faceWeight R a (F x) (splittingSection R ξ L₁ L₂).1 *
          faceWeight R a (G (-x)) (splittingSection R ξ L₁ L₂).2)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
