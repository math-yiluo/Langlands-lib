import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingTransport
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel

/-! # Proper Levi transfer on the completed discrete inducing spaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

/-- Realized actions on both parabolics and a unique unitary transfer at each `aθ`
for any pair of such actions. The source model can be chosen independently of `d`. -/
def InducedTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X Y : InducingParabolic D M)
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (d : AdelicGroupPoints F G),
    X.Transport Y (adjoint θ d) →
    ∀ (Γ : Subgroup (AdelicGroupPoints F G)), Γ = parabolicQuotientSubgroup F X.p X.iU X.l →
    ∀ (ω ξ : AdelicGroupPoints F G →* Circle) (hω : ∀ x ∈ Γ, ω x = 1),
    (∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, ω x = 1) →
    Continuous ω → Continuous ξ → (∀ x ∈ normOneSubgroup F G, ξ x = 1) →
    (∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ξ (adjoint θ d z) = ξ z * ω z) →
    let Γ' := Γ.map (adjoint θ d).toMonoidHom
    Nonempty (X.RealizedAction ξ Γ) ∧ Nonempty (Y.RealizedAction ξ Γ') ∧
    ∀ (B : X.RealizedAction ξ Γ) (C : Y.RealizedAction ξ Γ'),
      ∃ T : AdelicGroupPoints F G → X.Space ≃ₗᵢ[ℂ] Y.Space,
        (∀ a, RealizesTransfer θ ω Γ hω d a B.R C.R (T a)) ∧
        (∀ a x, T a x = characterTwist C.ρ ξ (a * d⁻¹) (T d x)) ∧
        ∀ a (S : X.Space ≃ₗᵢ[ℂ] Y.Space), RealizesTransfer θ ω Γ hω d a B.R C.R S → S = T a

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
