import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingTransport
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel

/-! # Change of parabolic and the proper Levi transfer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

/-- Transfer commutes with the standard changes of parabolic at zero on the two sides. -/
def TransferSquareStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X Y X' Y' : InducingParabolic D M)
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (d a : AdelicGroupPoints F G),
    X.Transport Y (adjoint θ d) → X'.Transport Y' (adjoint θ d) →
    X.Compatible X' → Y.Compatible Y' →
    ∀ (Γ Γ' : Subgroup (AdelicGroupPoints F G)) (ω ξ : AdelicGroupPoints F G →* Circle)
      (hω : ∀ x ∈ Γ, ω x = 1) (hω' : ∀ x ∈ Γ', ω x = 1),
    (∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, ω x = 1) →
    Continuous ω → Continuous ξ → (∀ x ∈ normOneSubgroup F G, ξ x = 1) →
    (∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ξ (adjoint θ d z) = ξ z * ω z) →
    ∀ (P : X.RealizedAction ξ Γ) (Q : Y.RealizedAction ξ (Γ.map (adjoint θ d).toMonoidHom))
      (P' : X'.RealizedAction ξ Γ') (Q' : Y'.RealizedAction ξ (Γ'.map (adjoint θ d).toMonoidHom))
      (T : X.Space ≃ₗᵢ[ℂ] Y.Space) (T' : X'.Space ≃ₗᵢ[ℂ] Y'.Space),
      RealizesTransfer θ ω Γ hω d a P.R Q.R T →
      RealizesTransfer θ ω Γ' hω' d a P'.R Q'.R T' →
    ∀ (A : X.Space ≃ₗᵢ[ℂ] X'.Space) (B : Y.Space ≃ₗᵢ[ℂ] Y'.Space),
      X.IsStandardAtZero X' (A : X.Space →L[ℂ] X'.Space) →
      Y.IsStandardAtZero Y' (B : Y.Space →L[ℂ] Y'.Space) →
      ∀ x, T' (A x) = B (T x)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
