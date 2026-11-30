import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationReduction
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof

/-!
# Separation of archimedean unitary characters

Trace class of smooth integrated operators supplies both inputs to the character
separation reduction.
-/

namespace Langlands.TraceFormula

universe uF uι uH uE

/-- The coefficient sum over the target's unitary equivalence class and the
occurrence implication for a summable family of archimedean characters. -/
theorem archimedeanUnitaryCharacterSeparation :
    ArchimedeanUnitaryCharacterSeparationStatement.{uF, uι, uH, uE} :=
  archimedeanUnitaryCharacterSeparation_of_traceClass.{uF, uι, uH, uE}
    archimedeanUnitaryTraceClass.{uF, uH} archimedeanUnitaryTraceClass.{uF, uE}

end Langlands.TraceFormula
