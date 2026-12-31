import Langlands.Stabilization.TwistedElliptic.SpecialPrenormCounterexample
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormMatrix
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealizationProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormReduction
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.PrenormExistenceProof

/-! # A quasi-semisimple identity admitting no special prenorm -/

noncomputable section
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

/-- The real unitary obstruction contradicts universal special existence,
including the special-pair assertion used in the reduction. -/
theorem specialPrenormCounterexample : SpecialPrenormCounterexampleStatement := by
  obtain ⟨G, hG, θ, L, D, σ, ρ, a, hθ, hσ, ha, hbar, _, hdet, him, hP, hu, hf⟩ :=
    specialPrenormRealization
  have hnone := specialPrenormObstruction.2 hG θ L D 1 σ hσ ρ σ.toRingEquiv.toRingHom a
    ha hbar hdet him hP hu hf
  have h : ¬ SpecialPrenormStatement.{0} := by
    intro hp
    obtain ⟨q, hq, _⟩ := ((hp hG θ L D).2 1 hθ).1.1
    exact hnone q hq
  exact ⟨⟨G, hG, θ, L, D, hθ, prenormExistence hG θ L D 1 hθ, hnone⟩, h,
    fun hq => h (specialPrenormReduction specialCentre prenormExistence hq specialInner)⟩

end Langlands.Stabilization.TwistedElliptic
