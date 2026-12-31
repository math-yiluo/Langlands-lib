import Langlands.Stabilization.TwistedElliptic.AdelicToralNeutralizationProof
import Langlands.Stabilization.TwistedElliptic.FiniteAmbientCocycle
import Langlands.Stabilization.TwistedElliptic.FiniteTransporterAssembly

/-! # Finite-place realization on the special transporter space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TransporterConcrete

universe u

/-- Apply toral neutralization to the stable cover and finite-place vanishing
of twisted first cohomology to the ambient cover. -/
theorem finiteTransporterRealization_of_neutralization
    (neutralize : AdelicToralNeutralizationStatement.{u}) :
    FiniteTransporterRealizationStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq δ x hx A z hz c hc
  have hS : L.SemiSpecial q := by
    obtain ⟨Q, hQ, hsp⟩ := hq
    exact hQ ▸ hsp.1
  have hin := Inputs.of_statements enlargementCoverKernel enlargementToralLift
    enlargementStablePreimage enlargementCentre coverGaloisContinuity
    geometricCoverFactorization enlargementAdelicFactorization P
  have hx' := (specialSpaceStatement hG D P hq).1.2.1 δ x hx
  have h₁ : A.HasFiniteCoboundaries := D.inner_finite_coboundary R.coverG A.U
    (fun σ => ⟨A.z σ, A.central σ, A.twist_eq σ⟩)
  obtain ⟨y, B, hy, hv, hB⟩ := A.realize_finite_cycle hin hS neutralize h₁ hx' z hz c hc
  exact ⟨y, B, c, hy, hv, rfl, hB⟩

/-- Realize the given cycle on a special transporter while preserving its
components at every infinite place. -/
theorem finiteTransporterRealization : FiniteTransporterRealizationStatement.{u} :=
  finiteTransporterRealization_of_neutralization adelicToralNeutralization

end Langlands.Stabilization.TwistedElliptic
