import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupQuotient
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCover
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSmoothBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The self-intertwining basis on a finite splitting cover -/

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

/-- A dimension bound and spanning by the projective operators give the
smooth basis on every splitting cover for the multiplier of a section. -/
def WeylBasisStatement : Prop :=
  ∀ (W : Type u) [Group W] [Finite W] (G : Type v) [Group G]
    (V : Type w) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (b : InvariantPositiveForm ρ)
    (U : WeylAction W b.NormedCarrier),
    (∀ w g x, U.op w (ρ g x) = ρ g (U.op w x)) →
    (∀ A : Module.End ℂ V, (∀ g x, A (ρ g x) = ρ g (A x)) →
      A ∈ Submodule.span ℂ (Set.range U.op)) →
    Nat.card U.R ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range U.op)) →
    Nonempty U.Representatives ∧
    ∀ t : U.Representatives,
      LinearIndependent ℂ (U.op ∘ t.rep) ∧
      ∃ η : CentralTwoCocycle U.R ℂˣ, WeylAction.HasMultiplier t η ∧
        (∃ (E : Type u) (_ : Group E) (_ : Fintype E), Nonempty (Splitting η E)) ∧
        ∀ (E : Type u) [Group E] [Fintype E] (s : Splitting η E),
          ∃ R : Representation ℂ E V, SmoothBasis s.p.ker s.character b R ∧
            ∀ r, R r = (s.ξ r : ℂ)⁻¹ • U.op (t.rep (s.p r))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
