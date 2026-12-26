import Langlands.TraceFormula.TwistedDiscrete.InducingTrace
import Langlands.TraceFormula.TwistedDiscrete.InducedHilbertSchmidt
import Langlands.TraceFormula.TwistedDiscrete.LeviSectionSpectrumProof
import Langlands.Stabilization.Spectral.InducedCentreProof

/-! # Estimates on the induced action by compression to discrete Levi sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)
  {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}

/-- Discrete support of the normalized Levi sections allows compression of the
operator-valued kernel: trace class on the canonical discrete spectrum of the
Levi gives Hilbert–Schmidt tests for the induced right action. -/
theorem hasHilbertSchmidtTests (hρ : X.IsRightAction ρ)
    (ht : CanonicalDiscreteTraceClass X.r.isCompatible.levi.isConnectedReductive) :
    HasHilbertSchmidtTests ρ :=
  X.hasHilbertSchmidtTests_of_sections hρ ht (fun hφ k => X.leviSection_mem_discreteSpectrum hφ k)

/-- Trace class on the canonical discrete spectrum of the Levi gives
Hilbert–Schmidt tests, a counted discrete spectrum and trace-class tests on the
normalized inducing space at zero. -/
theorem inducingTrace : InducingTraceStatement := by
  intro F _ _ G M _ _ _ _ _ D X ρ hρ ht
  have h := X.hasHilbertSchmidtTests hρ ht
  obtain ⟨K, n, Y, J, hK, hY⟩ := exists_compact_adaptedFrame D.hG D.hsmooth
  exact ⟨h, ⟨h.countedSpectrum D.hG hρ.norm hρ.continuous
    (Langlands.Stabilization.Spectral.inducedCentre X hρ) hY hK⟩,
    h.traceClass D.hG hρ.norm hρ.continuous⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
