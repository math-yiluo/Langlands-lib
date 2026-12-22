import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupPacket
import Langlands.Representation.Unitary.Completion

/-! # Passing the smooth self-intertwining algebra to the Hilbert completion -/

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

/-- The algebraic basis hypotheses on smooth vectors. Independence is stated
at the identity since multiplication translates any relation to that case. -/
structure SmoothBasis {E : Type u} [Group E] (Z : Subgroup E) (χ : Z →* ℂˣ)
    {G : Type v} [Group G] {V : Type w} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ)
    (R : Representation ℂ E V) : Prop where
  central : Z ≤ Subgroup.center E
  inverse : ∀ z : Z, R z.val = (χ z : ℂ)⁻¹ • 1
  invariant : ∀ r x y, b.inner (R r x) (R r y) = b.inner x y
  commutes : ∀ r g x, R r (ρ g x) = ρ g (R r x)
  span : ∀ A : Module.End ℂ V, (∀ g x, A (ρ g x) = ρ g (A x)) →
    A ∈ Submodule.span ℂ (Set.range R)
  independent : (1 : Module.End ℂ V) ∉ Submodule.span ℂ (R '' (Z : Set E)ᶜ)

/-- Admissibility identifies fixed spaces under completion and permits
restriction of the bounded commutant to the smooth vectors. -/
def SmoothBasisStatement : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    (∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K) →
    ∀ (V : Type w) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
    IsAdmissible ρ → ∀ b : InvariantPositiveForm ρ,
      (∀ K : OpenSubgroup G,
        (fixedVectors ρ K.toSubgroup).map b.toHilbert =
          fixedVectors b.completedRepresentation K.toSubgroup ∧
        FiniteDimensional ℂ (fixedVectors b.completedRepresentation K.toSubgroup)) ∧
      ∀ (E : Type u) [Group E] (Z : Subgroup E) (χ : Z →* ℂˣ) (R : Representation ℂ E V),
        SmoothBasis Z χ b R →
        ∃ T : E →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion),
          (∀ r v, T r (b.toHilbert v) = b.toHilbert (R r v)) ∧
          (∀ r x, ‖T r x‖ = ‖x‖) ∧
          IntertwiningBasis Z χ b.completedRepresentation T

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
