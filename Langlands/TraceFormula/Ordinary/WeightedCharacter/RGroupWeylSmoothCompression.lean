import Langlands.Representation.Plancherel.NormalizedCompactPicture
import Langlands.Representation.Jacquet.CanonicalLiftDefinitions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth compression in the compact picture of normalized induction -/

noncomputable section

open scoped NNReal ContDiff
open Langlands.Aubert.General Langlands.Jacquet Langlands.Plancherel

universe u v w r s

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- With fixed vectors identified by compact restriction, every compressed
translation varies smoothly in a pointwise smooth family of unramified twists. -/
def WeylSmoothCompressionStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (P M N : Subgroup G) (d : IsSemidirectDecomposition P M N)
    (K : OpenSubgroup G) (hN : IsClosed (N : Set G)) (hP : IsClosed (P : Set G))
    (hK : IsCompact (K : Set G)) (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
    (I : Type v) (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
    (hr : Continuous d.projection) (A : SmoothRep.{0, u, w} ℂ M)
    (V : Type r) [NormedAddCommGroup V] [NormedSpace ℝ V] (χ : V → unramifiedCharacters ν),
    (∀ m : M, ContDiff ℝ ∞ (fun t => ((χ t).val m : ℂ))) →
    ∀ (H : OpenSubgroup G) (hH : IsCompact (H : Set G)), H ≤ K →
    let E := (normalizedInductionFunctor d hN).obj A
    let B := fun t => A.twist (χ t).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν (χ t))
    let D := fun t => (normalizedInductionFunctor d hN).obj (B t)
    let κ := normalizedInductionCompactEquiv d K hN hP hK hPK A
    let κ' := fun t => unramifiedNormalizedInductionCompactEquiv d K hN hP hK hPK ν hν hr (χ t) A
    ∀ (X : Type s) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
      (j : X ≃ₗ[ℂ] fixedVectors E.representation H.toSubgroup),
    ∃ e : ∀ t : V, X ≃ₗ[ℂ] fixedVectors (D t).representation H.toSubgroup,
      (∀ t x, κ' t (e t x).val = κ (j x).val) ∧
      ∀ g : G, ContDiff ℝ ∞ (fun t => LinearMap.toContinuousLinearMap ((e t).symm.conj
        (compressedAction (D t).representation (D t).isSmooth H hH g)))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
