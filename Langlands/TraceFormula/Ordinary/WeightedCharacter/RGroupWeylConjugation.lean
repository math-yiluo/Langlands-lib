import Langlands.Representation.Plancherel.CoefficientTensorForm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.FourierTransform

/-! # Unitary implementation of a factorized coefficient tensor automorphism -/

noncomputable section

open scoped TensorProduct
open Langlands.Plancherel Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v

/-- A product of linear maps on coefficient tensors that preserves all matrix
coefficients and the canonical tensor form is implemented by a unitary
self-intertwiner. The tensor action determines it up to scalar. -/
def WeylConjugationStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : SmoothRep.{0, u, v} ℂ G) [Nontrivial A] (b : InvariantPositiveForm A.representation)
    (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (hA : IsAdmissible A.representation),
    (∀ U V : A.representation.Equiv A.representation,
      coefficientTensorCongr (A := A) (B := A) U = coefficientTensorCongr (A := A) (B := A) V →
      ∃ c : ℂˣ, ∀ x, U x = (c : ℂ) • V x) ∧
    (∀ U : A.representation.Equiv A.representation, (∀ x y, b.inner (U x) (U y) = b.inner x y) →
      ∀ v y x : A, coefficientTensorToEnd A
          (coefficientTensorCongr (A := A) (B := A) U (v ⊗ₜ[ℂ] b.toSmoothDual A.isSmooth y)) x =
        b.inner (U y) x • U v) ∧
    ∀ T : CoefficientTensor A ≃ₗ[ℂ] CoefficientTensor A,
      (∃ (f : Module.End ℂ A) (g : Module.End ℂ (SmoothDual A.representation)),
        ∀ v ℓ, T (v ⊗ₜ[ℂ] ℓ) = f v ⊗ₜ[ℂ] g ℓ) →
      (∀ z, coefficientTensorMap A (T z) = coefficientTensorMap A z) →
      (∀ z w, (coefficientTensorInvariantForm A hcof hA b).inner (T z) (T w) =
        (coefficientTensorInvariantForm A hcof hA b).inner z w) →
      ∃ U : A.representation.Equiv A.representation,
        (∀ x y, b.inner (U x) (U y) = b.inner x y) ∧
        T = coefficientTensorCongr (A := A) (B := A) U

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
