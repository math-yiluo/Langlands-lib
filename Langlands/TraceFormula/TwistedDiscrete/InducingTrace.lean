import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass
import Langlands.TraceFormula.TwistedDiscrete.HilbertSchmidtCount

/-! # From the canonical discrete trace on the Levi to the induced action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-- Trace class on the canonical discrete spectrum of the Levi suffices for
Hilbert–Schmidt tests, trace-class tests and a counted spectrum on the full
normalized inducing space at zero. -/
def InducingTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}, X.IsRightAction ρ →
    CanonicalDiscreteTraceClass X.r.isCompatible.levi.isConnectedReductive →
      HasHilbertSchmidtTests ρ ∧ Nonempty (CountedDiscreteSpectrum D.hsmooth ρ) ∧
        ∀ f : CompactTest F G, ∃ T : X.Space →L[ℂ] X.Space, IsTraceClass T ∧
          ∀ y, T y = ∫ g, f.val g • ρ g y ∂Measure.haar

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
