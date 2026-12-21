import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.Global.AdelicWeilPointTransport

/-! # Rational Jordan decomposition and the partition of the principal subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Global AdelicGroupPoints

/-- Existence and uniqueness in left coordinates, and the resulting disjoint
partition by rational conjugacy classes of quasi-semisimple parts. -/
def JordanStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ θ : G ≅ G,
      let Γ := rationalSubgroup F G
      (∀ d : rationalPoints G, ∃! s, IsSemisimplePart θ d s) ∧
      (∀ d ∈ Γ, ∃! o : Classes θ, d ∈ o.val) ∧
      ∀ o : Classes θ, o.val.Nonempty ∧ o.val ⊆ Γ ∧
        ∀ g ∈ Γ, ∀ d ∈ Γ, g⁻¹ * d * adelicPointsIso F θ g ∈ o.val ↔ d ∈ o.val

end Langlands.TraceFormula.GeometricKernel
