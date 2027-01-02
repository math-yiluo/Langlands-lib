import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeylMeasure
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoConvergence

/-! # Existence of the SL₂ truncation asymptotic -/

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- Kernel integrability and the existence of an asymptotic constant term. -/
theorem localTruncation : SLTwoLocalTruncationStatement.{u} :=
  localTruncation_of_weyl convergence ordinaryWeylFamily

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
