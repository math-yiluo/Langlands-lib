import Langlands.Stabilization.TwistedElliptic.AdelicCosetComparison
import Langlands.Stabilization.TwistedElliptic.GeomAdelicTorsor

/-! # Reduction of the adelic comparison to triviality of geometric adelic torsors -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Triviality of connected reductive torsors over the geometric adeles suffices for the comparison. -/
def AdelicComparisonReductionStatement : Prop :=
  GeomAdelicTorsorStatement.{u} → AdelicComparisonStatement.{u}

end Langlands.Stabilization.TwistedElliptic
