import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeylMeasure
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoConvergence

/-! # The lattice-weight geometric expansion on SL₂ -/

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- Identification of the local distribution with its geometric constant term. -/
theorem geometricExpansion : SLTwoGeometricExpansionStatement.{u} :=
  geometricExpansion_of_weyl uniqueConstantTerm convergence ordinaryWeylFamily

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
