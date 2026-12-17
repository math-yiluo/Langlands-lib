import Langlands.TraceFormula.TwistedDiscrete.Basic

/-! # Transport of the discrete part under a twist: statements

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1204. For a norm-preserving representation `ρ` of a group `G` on a complex
Hilbert space `H` and a unitary operator `U` with `ρ(θ g) U = ω(g) U ρ(g)`, these statements
describe how `U` acts on the irreducible subrepresentations, on the closed discrete part
`discretePart ρ`, on its isotypic parts and on multiplicity spaces.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe uG uH

/-- **Transport under the twist.** The twist maps irreducible subrepresentations to
irreducible subrepresentations, preserves the closed discrete part, maps the isotypic part of
`V` to the isotypic part of `U V`, permutes the isotypic parts, and fixes the isotypic part of
an irreducible `V` exactly when `V` has a twisted self-intertwiner. -/
def TransportStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H),
    TwistCovariant ρ θ ω U →
      (∀ V, IsIrreducibleSubrepresentation ρ V →
        IsIrreducibleSubrepresentation ρ (twistImage U V)) ∧
      twistImage U (discretePart ρ) = discretePart ρ ∧
      (∀ V, twistImage U (isotypicPart ρ hρ V) = isotypicPart ρ hρ (twistImage U V)) ∧
      (∀ E, E ∈ isotypicParts ρ hρ ↔ twistImage U E ∈ isotypicParts ρ hρ) ∧
      ∀ V, IsIrreducibleSubrepresentation ρ V →
        (twistImage U (isotypicPart ρ hρ V) = isotypicPart ρ hρ V ↔
          ∃ A : V ≃ₗᵢ[ℂ] V, IsTwistedSelfIntertwiner ρ θ ω V A)

/-- **Isotypic decomposition of the discrete part.** An irreducible subrepresentation lies in
its isotypic part, which is a closed invariant subspace of the discrete part; two isotypic
parts are equal exactly for unitarily equivalent irreducibles and orthogonal otherwise; the
isotypic parts span a dense subspace of the discrete part; and an operator in the
bicommutant maps every closed invariant subspace into itself. -/
def IsotypicDecompositionStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖),
    (∀ V, IsIrreducibleSubrepresentation ρ V →
      V ≤ isotypicPart ρ hρ V ∧ isotypicPart ρ hρ V ≤ discretePart ρ ∧
        ∀ g, ∀ x ∈ isotypicPart ρ hρ V, ρ g x ∈ isotypicPart ρ hρ V) ∧
    (∀ V W, IsIrreducibleSubrepresentation ρ V → IsIrreducibleSubrepresentation ρ W →
      (isotypicPart ρ hρ V = isotypicPart ρ hρ W ↔
        W ∈ equivalentIrreducibles (boundedAction ρ hρ) V) ∧
      (isotypicPart ρ hρ V ≠ isotypicPart ρ hρ W →
        (isotypicPart ρ hρ V).IsOrtho (isotypicPart ρ hρ W))) ∧
    (sSup (isotypicParts ρ hρ)).topologicalClosure = discretePart ρ ∧
    ∀ X : H →L[ℂ] H, IsInBicommutant ρ X →
      ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ g, ∀ x ∈ Q, ρ g x ∈ Q) →
        ∀ x ∈ Q, X x ∈ Q

/-- **The twist on the multiplicity space.** The multiplicity space of an irreducible `P`
lies in the isotypic part of `P`. For a twisted self-intertwiner `A` of `P`, the induced
operator `B_A` on the multiplicity space is a surjective isometry. Any other twisted
self-intertwiner is `c A` for a scalar `c` of absolute value one, and then
`B_{c A} = c⁻¹ B_A`. -/
def MultiplicityTwistStatement : Prop :=
  ∀ {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (θ : G ≃* G) (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H) (hU : TwistCovariant ρ θ ω U)
    (P : PointedIrreducible ρ),
    multiplicity hρ P ≤ isotypicPart ρ hρ P.space ∧
    ∀ (A : P.space ≃ₗᵢ[ℂ] P.space) (hA : IsTwistedSelfIntertwiner ρ θ ω P.space A),
      (∀ m, ‖twistedMultiplicityOperator hρ hU P A hA m‖ = ‖m‖) ∧
      Function.Surjective (twistedMultiplicityOperator hρ hU P A hA) ∧
      ∀ (A' : P.space ≃ₗᵢ[ℂ] P.space) (hA' : IsTwistedSelfIntertwiner ρ θ ω P.space A'),
        ∃ c : Circle, (∀ x, A' x = (c : ℂ) • A x) ∧
          ∀ m, twistedMultiplicityOperator hρ hU P A' hA' m =
            (c : ℂ)⁻¹ • twistedMultiplicityOperator hρ hU P A hA m

end Langlands.TraceFormula.TwistedDiscrete
