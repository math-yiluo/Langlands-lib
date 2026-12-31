import Langlands.Stabilization.TwistedElliptic.KappaOrbitalReductionProof
import Langlands.Stabilization.TwistedElliptic.KappaPairingProof
import Langlands.Stabilization.TwistedElliptic.AdelicOrbitSignProof
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointProperProof
import Langlands.Stabilization.TwistedElliptic.AdelicCosetAssembly
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerClosedProof
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts

/-! # Properness and convergence of the twisted κ-orbital integrals -/

namespace Langlands.Stabilization.TwistedElliptic

open Kappa

universe u

/-- The endpoint geometry and the convergence assertions for both orbital tests. -/
theorem kappaOrbital : KappaOrbitalStatement.{u} := by
  obtain ⟨he, hc⟩ := proper_of_endpoint adelicCoset adelicEndpointProper
  have hs : KappaSignStatement.{u} := sign_of_orbit adelicCoset adelicOrbitSign
  intro F _ _ G hG θ h1 hr p dx hdx
  have hreg : dx.Regular := by
    obtain ⟨S, P, hm⟩ := hdx
    exact (P.regular_invariant_of_measures P.isClosed_stab hm).1
  have hgeo : Geometry p dx :=
    ⟨he hG θ h1 hr p dx hdx, hc hG θ h1 hr p dx hdx, hs hG θ h1 hr p dx hdx⟩
  let := dx.topology
  have : T2Space (Space p) := hreg.1
  have : SecondCountableTopology (Space p) := hreg.2.2.1
  refine ⟨hgeo, fun R κ => ?_⟩
  have hpair := kappaPairing hG θ h1 hr p dx hdx R κ
  refine ⟨hpair, fun f hf => ?_⟩
  have hfc : Continuous f := hf.1.1
  have hfs : HasCompactSupport f := hf.2.1
  have hpb := comp_of_isProperMap hgeo.1 hfc hfs
  refine ⟨good_of_pullback p R dx κ f hreg hgeo hpair hpb.1 hpb.2, fun dz hdz => ?_⟩
  have : dz.IsHaarMeasure := hdz.1
  have hav := fixedAverage_comp hgeo.2.1 dz hfc hfs
  exact good_of_pullback p R dx κ (fixedAverage dz f) hreg hgeo hpair hav.1 hav.2

end Langlands.Stabilization.TwistedElliptic
