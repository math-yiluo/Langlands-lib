import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGeometricExpansion
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTransition

/-! # The volume-weight geometric expansion on SL₂ -/

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- Corrected geometric expansion with lattice-normalized volume. -/
theorem volumeExpansion : SLTwoVolumeExpansionStatement.{u} :=
  volumeExpansion_of_geometric uniqueConstantTerm geometricExpansion convergence

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
