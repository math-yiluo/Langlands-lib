import Langlands.TraceFormula.Local.ConstantTerm.Auxiliary
import Langlands.TraceFormula.Local.ConstantTerm.GLTwo
import Langlands.TraceFormula.Local.ConstantTerm.Smooth

/-! # The normalized local constant term: the combined statement -/

namespace Langlands.TraceFormula.Local.ConstantTerm

universe u v w z

/-- The statements on the normalized constant term `f ↦ f_{M,ω}` of the modules `Basic`,
`Parabolic`, `Smooth`, `Auxiliary` and `GLTwo`, together. -/
def NormalizedConstantTermStatement : Prop :=
  ConstantTermStatement.{u, v, w, z} ∧ ConstantTermParabolicStatement.{u, v, w, z} ∧
    ConstantTermSchwartzStatement.{u, v, w, z} ∧ ConstantTermSmoothnessStatement.{u, v, w, z} ∧
    AuxiliaryStatement.{u, v, w, z} ∧
    GLTwo.GLTwoStatement.{u}

end Langlands.TraceFormula.Local.ConstantTerm
