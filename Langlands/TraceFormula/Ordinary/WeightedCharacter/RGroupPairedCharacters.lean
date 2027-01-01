import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSemistandardCharacters
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzDual
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzSlice

/-! # The paired R-group character on the two-place invariant quotient -/

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open HarishChandraSchwartz (CompactOpenSubgroup)
open InvariantSchwartz (eval virtualEval projection)
open CentralSchwartz (Product tensor)

universe u v w x y z t

/-- Evaluation on the diagonal packet, with the arguments of the weighted sum
in the order of Arthur's elliptic tempered character formula (4.3). -/
def DiagonalEvaluation {E : Type u} [Group E] [Fintype E] {D : Subgroup E} {χ : D →* ℂˣ}
    {P : Type y} {Q : Type z} (idx : Label D χ → P) (dual : P → Q)
    {V : Type t} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    (Θ : P × Q → V →L[ℂ] ℂ) : Prop :=
  ∀ (r : E) (F : InvariantSchwartz Θ) (J : Q × P → ℂ),
    (∀ a b, J (dual (idx b), idx a) = eval Θ (idx a, dual (idx b)) F) →
      weightedSum idx dual r J = virtualEval Θ (diagonal idx dual r) F

/-- The diagonal character evaluated on the product space and on conjugated
elementary tensors. The ambient family need only agree on the packet pairs. -/
def Packet.HasPairedCharacters {E : Type u} [Group E] [Fintype E]
    {D : Subgroup E} {χ : D →* ℂˣ} {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Nonempty (CompactOpenSubgroup G)]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)} (q : Packet D χ ρ R)
    (Z : Subgroup G) (ζ : Z →* Circle) (Ξ σ : G → ℝ)
    (hΞ : ∀ x, 0 < Ξ x) (hσ : ∀ x, 0 ≤ σ x)
    (μ : Measure G) [μ.IsHaarMeasure] (μZ : Measure Z) [μZ.IsHaarMeasure] : Prop :=
  ∃ (dual : UnitaryClass.{v,w} G → UnitaryClass.{v,w} G)
    (C : CentralSchwartz Ξ σ Z ζ ≃L⋆[ℂ] CentralSchwartz Ξ σ Z ζ⁻¹)
    (L : E → CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ)
    (θ : Label D χ → CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ)
    (ψ : Label D χ → CentralSchwartz Ξ σ Z ζ⁻¹ →L[ℂ] ℂ)
    (T : Label D χ × Label D χ → Product Ξ σ Z ζ Ξ σ Z ζ⁻¹ →L[ℂ] ℂ),
    (∀ π τ, π.IsContragredient τ ↔ τ = dual π) ∧
    (∀ f x, C f x = conj (f x)) ∧
    (∀ (r : E) (f : CentralSchwartz Ξ σ Z ζ) (F : C_c(G, ℂ)),
      CentralLift.project μZ ζ F = (f : G → ℂ) →
        IsTraceClass ((R r).comp (q.integrated μ F)) ∧
        L r f = operatorTrace ((R r).comp (q.integrated μ F))) ∧
    (∀ a, (q.classes a).HasCharacter ζ ∧ (dual (q.classes a)).HasCharacter ζ⁻¹ ∧
      (q.classes a).HasSchwartzTrace ζ μ μZ (θ a) ∧
      (dual (q.classes a)).HasSchwartzTrace ζ⁻¹ μ μZ (ψ a) ∧
      ∀ f, ψ a (C f) = conj (θ a f)) ∧
    (∀ a b F, ∃ k : CentralSchwartz Ξ σ Z ζ, T (a,b) F = θ a k ∧
      ∀ x, ∃ g : CentralSchwartz Ξ σ Z ζ⁻¹, (∀ y, g y = F (x,y)) ∧ k x = ψ b g) ∧
    (∀ a b f g, T (a,b) (tensor hΞ hΞ hσ hσ f (C g)) = θ a f * conj (θ b g)) ∧
    (∀ r f g, virtualEval T (diagonal id id r) (projection T (tensor hΞ hΞ hσ hσ f (C g))) =
      L r f * conj (L r g)) ∧
    ∀ (P : Type y) (Q : Type z) (idx : Label D χ → P) (d : P → Q)
      (Θ : P × Q → Product Ξ σ Z ζ Ξ σ Z ζ⁻¹ →L[ℂ] ℂ),
      (∀ a b, Θ (idx a, d (idx b)) = T (a,b)) →
      DiagonalEvaluation idx d Θ ∧ ∀ r F,
        virtualEval Θ (diagonal idx d r) (projection Θ F) =
          virtualEval T (diagonal id id r) (projection T F)

/-- The formal weighted sum on any invariant image and its realization by
iterated traces on the product central Schwartz space of a packet. -/
def PairedCharactersStatement : Prop :=
  (∀ {E : Type u} [Group E] [Fintype E] {D : Subgroup E} {χ : D →* ℂˣ}
    {P : Type y} {Q : Type z} (idx : Label D χ → P) (dual : P → Q)
    {V : Type t} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]
    (Θ : P × Q → V →L[ℂ] ℂ), DiagonalEvaluation idx dual Θ) ∧
  ∀ (E : Type u) [Group E] [Fintype E] (D : Subgroup E) (χ : D →* ℂˣ)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)) (q : Packet D χ ρ R)
    (Z : Subgroup G) (ζ : Z →* Circle) (Ξ σ : G → ℝ)
    (hΞ : ∀ x, 0 < Ξ x) (hσ : ∀ x, 0 ≤ σ x)
    (μ : Measure G) [μ.IsHaarMeasure] (μZ : Measure Z) [μZ.IsHaarMeasure],
    Packet.HasSchwartzCharacters.{u,v,w,x} q Z ζ Ξ σ μ μZ →
      Packet.HasPairedCharacters.{u,v,w,y,z} q Z ζ Ξ σ hΞ hσ μ μZ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
