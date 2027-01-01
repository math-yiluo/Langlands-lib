import Langlands.TraceFormula.Ordinary.UnitaryClass

/-! # The unitary contragredient in the two-factor character formula -/

open MeasureTheory
open scoped CompactlySupported ComplexConjugate InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.UnitaryClass

universe u v

/-- Antiunitary equivalence of the irreducible actions, the conjugate
Hilbert space description of the unitary contragredient. -/
def IsContragredient {G : Type u} [Group G] [TopologicalSpace G]
    (π τ : UnitaryClass.{u,v} G) : Prop :=
  ∃ e : π.model.P.space ≃ₗᵢ⋆[ℂ] τ.model.P.space,
    (∀ x y, ⟪e x, e y⟫_ℂ = conj ⟪x, y⟫_ℂ) ∧
    ∀ g x, e (π.model.act g x) = τ.model.act g (e x)

/-- The contragredient involution, with the central character, character
on conjugated tests and compatibility with central projection. -/
def ContragredientStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G],
    ∃ dual : UnitaryClass.{u,v} G → UnitaryClass.{u,v} G,
      Function.Involutive dual ∧
      (∀ π τ, IsContragredient π τ ↔ τ = dual π) ∧
      (∀ (π : UnitaryClass.{u,v} G) (Z : Subgroup G) (ζ : Z →* Circle),
        π.HasCharacter ζ ↔ (dual π).HasCharacter ζ⁻¹) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
        (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (F : C_c(G, ℂ)),
        (∀ π, (π.Traceable μ F ↔ (dual π).Traceable μ (star F)) ∧
          (π.Traceable μ F → (dual π).character μ (star F) = conj (π.character μ F))) ∧
        ∀ (Z : Subgroup G) (ζ : Z →* Circle) (μZ : Measure Z) (g : G),
          CentralLift.project μZ ζ⁻¹ (star F) g = conj (CentralLift.project μZ ζ F g)

end Langlands.TraceFormula.Ordinary.UnitaryClass
