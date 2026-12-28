import Langlands.Representation.Aubert.General.InductionCarrierTransport
import Langlands.Representation.Jacquet.Normalized

/-! # Jacquet evaluation of intertwining equivalences and scalar returns -/

noncomputable section

universe u v w r

open Langlands.Aubert.General Langlands.Jacquet

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- Evaluation at one after a family of normalized induction equivalences
produces normalized Jacquet quotients. A return by a Levi equivalence is
scalar independently of the choice of return, and the resulting scalar locus
separates the quotient maps up to target equivalence. -/
def WeylEvaluationStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (P M N : Subgroup G) (d : IsSemidirectDecomposition P M N)
    (hN : IsClosed (N : Set G)), IsUnimodularModulus N hN → Continuous d.projection →
    ∀ (A : SmoothRep.{0, u, v} ℂ M), A.IsAdmissible → A.IsIrreducible →
    ∀ (ι : Type r) (D : ι → SmoothRep.{0, u, w} ℂ M), (∀ i, (D i).IsIrreducible) →
    let E := (normalizedInductionFunctor d hN).obj A
    let δ := HaarModulus.closedRestrictCharacter N hN M d.levi_le_normalizer
    let σ := normalizedActionOfModulus E.representation N M d.levi_le_normalizer δ
    ∀ V : ∀ i, E.representation.Equiv ((normalizedInductionFunctor d hN).obj (D i)).representation,
    let B := {i | ∃ e : (D i).representation.Equiv A.representation, ∃ c : ℂˣ,
      ∀ x, normalizedInductionEquivOfEquiv d hN e (V i x) = (c : ℂ) • x}
    ∃ f : ∀ i, σ.IntertwiningMap (D i).representation,
      (∀ i x, f i (Jacquet.mk E.representation N x) =
        Induction.eval P (inducingRepresentation d hN (D i)) (V i x) 1) ∧
      (∀ i, f i ≠ 0) ∧ (∀ i, Function.Surjective (f i)) ∧
      (∀ i (e : (D i).representation.Equiv A.representation),
        i ∈ B ↔ ∃ c : ℂˣ, ∀ x, normalizedInductionEquivOfEquiv d hN e (V i x) = (c : ℂ) • x) ∧
      (∀ i j (e : (D i).representation.Equiv (D j).representation),
        (∀ y, f j y = e (f i y)) ↔ ∀ x, V j x = normalizedInductionEquivOfEquiv d hN e (V i x)) ∧
      ∀ i ∈ B, ∀ j ∉ B, ¬ ∃ e : (D i).representation.Equiv (D j).representation,
        ∀ y, f j y = e (f i y)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
