import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupResolution
import Langlands.TraceFormula.Ordinary.UnitaryClass

/-! # Unitary classes from the self-intertwining operators -/

noncomputable section

universe u v w

open Langlands.Analysis

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] {G : Type v} [Group G]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The central character and basis conditions for a finite cover acting by
self-intertwiners of the ambient representation. -/
structure IntertwiningBasis (Z : Subgroup E) (χ : Z →* ℂˣ)
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)) : Prop where
  central : Z ≤ Subgroup.center E
  inverse : ∀ z : Z, R z.val = (χ z : ℂ)⁻¹ • 1
  commutes : ∀ r g x, R r (ρ g x) = ρ g (R r x)
  span : ∀ A : H →L[ℂ] H, (∀ g x, A (ρ g x) = ρ g (A x)) →
    A ∈ Submodule.span ℂ (Set.range R)
  independent : (1 : H →L[ℂ] H) ∉ Submodule.span ℂ (R '' (Z : Set E)ᶜ)

variable [Fintype E] [TopologicalSpace G]

/-- Pointed irreducible subspaces in the induced Hilbert space. -/
structure Packet (Z : Subgroup E) (χ : Z →* ℂˣ)
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)) where
  isometry : ∀ g x, ‖ρ g x‖ = ‖x‖
  continuous : ∀ x, Continuous (fun g => ρ g x)
  irreducible (a : Label Z χ) : IsIrreducibleSubrepresentation ρ (constituent R a)
  point (a : Label Z χ) : constituent R a
  norm_point (a : Label Z χ) : ‖point a‖ = 1

variable {Z : Subgroup E} {χ : Z →* ℂˣ}
  {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)} [CompleteSpace H]

/-- The unitary model of a member of the packet. -/
def Packet.model (q : Packet Z χ ρ R) (a : Label Z χ) : UnitaryModel G where
  E := H
  ρ := ρ
  isometry := q.isometry
  continuous := q.continuous
  P := ⟨constituent R a, q.irreducible a, q.point a, q.norm_point a⟩

/-- Passage to unitary equivalence classes. -/
def Packet.classes (q : Packet Z χ ρ R) (a : Label Z χ) : UnitaryClass G :=
  UnitaryClass.ofModel (q.model a)

/-- The intertwining basis gives inequivalent irreducible constituents with
the prescribed scalar action of every subgroup acting by scalars on the ambient space. -/
def PacketStatement : Prop :=
  ∀ (E : Type u) [Group E] [Fintype E] (Z : Subgroup E) (χ : Z →* ℂˣ)
    (G : Type v) [Group G] [TopologicalSpace G]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation ℂ G H) (R : E →* (H →L[ℂ] H)),
    (∀ g x, ‖ρ g x‖ = ‖x‖) → (∀ x, Continuous (fun g => ρ g x)) →
    IntertwiningBasis Z χ ρ R →
    ∃ q : Packet Z χ ρ R, Function.Injective q.classes ∧
      ∀ (C : Subgroup G) (ζ : C →* Circle), (∀ z : C, ∀ x, ρ z.val x = (ζ z : ℂ) • x) →
        ∀ a, (q.classes a).HasCharacter ζ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
