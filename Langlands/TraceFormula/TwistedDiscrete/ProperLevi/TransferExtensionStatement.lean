import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator

/-! # Extension of the proper Levi transfer from the rational base point -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe uG uH

/-- A comparison of the two spaces of functions and their norms at `γ = u` suffices to
construct the transfer for all `γ = aθ`. The normalization `u = dθ` gives the translation
by `a * d⁻¹` on the target. -/
def TransferExtensionStatement : Prop :=
  ∀ {G : Type uG} [Group G]
    {HP HQ : Type uH} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP] [CompleteSpace HP]
    [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ] [CompleteSpace HQ]
    {ρP : Representation ℂ G HP} {ρQ : Representation ℂ G HQ}
    (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G) (hω : ∀ x ∈ Γ, ω x = 1) (d : G)
    (RP : Realization ρP Γ) (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom)),
    (∀ g x, ‖ρQ g x‖ = ‖x‖) →
    Set.range (fun x : RP.forms => transfer θ ω Γ hω d d (RP.eval x)) = Set.range RQ.eval →
    (∀ (x : RP.forms) (y : RQ.forms), RQ.eval y = transfer θ ω Γ hω d d (RP.eval x) →
      ‖(y : HQ)‖ = ‖(x : HP)‖) →
    ∃ T : G → HP ≃ₗᵢ[ℂ] HQ,
      (∀ a, RealizesTransfer θ ω Γ hω d a RP RQ (T a)) ∧
      (∀ a x, T a x = ρQ (a * d⁻¹) (T d x)) ∧
      ∀ a (S : HP ≃ₗᵢ[ℂ] HQ), RealizesTransfer θ ω Γ hω d a RP RQ S → S = T a

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
