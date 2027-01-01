import Langlands.TraceFormula.Ordinary.LocalTrace.ConstantTermUnique
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticBound

/-! # Absolute convergence of the geometric terms for SL₂ -/

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- Convergence of the truncated diagonal kernel and the split and elliptic orbital terms
for Hecke tests with a common inverse central character. -/
theorem convergence : SLTwoConvergenceStatement.{u} :=
  convergence_of_uniqueConstantTerm uniqueConstantTerm.{0, 0}

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
