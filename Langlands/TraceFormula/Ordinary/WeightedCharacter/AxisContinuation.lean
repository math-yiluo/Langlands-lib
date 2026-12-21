import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisRatio
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalization
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeights

/-! # Continuation of the µ-normalized scalar chamber sum on the unitary axis -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

section Families

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (A : Finset E) (r s : E → ℂ → ℂ)
    (T : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ)

/-- A chamber germ for each base parameter, jointly analytic at zero displacement. -/
def AnalyticChambers : Prop :=
  ∀ x, IsFamilyGerm R a (T x) ∧ ∀ S ∈ parabolics R a,
    AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a => T p.1 S p.2) (x, 0)

/-- Base parameters where every individual factor is analytic and nonzero. -/
def regularAxis : Set (StrongDual ℝ a) :=
  {x | ∀ α ∈ A, let z := axis (x (restrictedRoot a α))
    AnalyticAt ℂ (r α) z ∧ AnalyticAt ℂ (s α) z ∧ r α z ≠ 0 ∧ s α z ≠ 0}

/-- Restrict a rank-one factor to the shifted imaginary line through `x`. -/
def onRootLine (x : StrongDual ℝ a) (α : E) (t : ℝ) : ℂ :=
  r α (axis (x (restrictedRoot a α) + t))

/-- On regular parameters recover the unnormalized family from the `r`-normalized one
and multiply by the half shift of the inverse product of the opposite factors. -/
def regularMuFamily (x : StrongDual ℝ a) :=
  let f := onRootLine a r x
  let g := onRootLine a s x
  muNormalize a A (fun α t => (f α t * g α t)⁻¹)
    (correct a A (fun α => relShift (f α)) (T x))

/-- Use the regularized quotient before taking half shifts, even at a pole. -/
def canonicalFamily (x : StrongDual ℝ a) :=
  let q := onRootLine a (fun α => axisRatio (r α) (s α)) x
  correct a A (fun α t => relShift (q α) (t / 2)) (T x)

/-- The continued value of the µ-normalized chamber sum. -/
def canonicalWeight (x : StrongDual ℝ a) :=
  weight R a (canonicalFamily a A r s T x)

end Families

/-- Scalar continuation in the proof of Arthur 1998, Proposition 2.3. -/
def AxisContinuationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ T : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ, AnalyticChambers R a T →
      Dense (regularAxis a A r s) ∧
      AnalyticChambers R a (canonicalFamily a A r s T) ∧
      (∀ x, HasWeight R a (canonicalFamily a A r s T x) (canonicalWeight R a A r s T x)) ∧
      AnalyticOnNhd ℝ (canonicalWeight R a A r s T) Set.univ ∧
      (∀ x ∈ regularAxis a A r s,
        HasWeight R a (regularMuFamily a A r s T x) (canonicalWeight R a A r s T x)) ∧
      (∀ z : StrongDual ℝ a → ℂ, Continuous z →
        (∀ x ∈ regularAxis a A r s, HasWeight R a (regularMuFamily a A r s T x) (z x)) →
        z = canonicalWeight R a A r s T)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
