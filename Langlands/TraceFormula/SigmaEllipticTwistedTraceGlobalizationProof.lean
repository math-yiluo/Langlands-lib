import Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction
import Langlands.TraceFormula.SigmaTwistedTraceGlobalizationProof

/-! # Proof of the σ-elliptic twisted trace globalization with fixed central character

`sigmaEllipticTwistedTraceGlobalization` proves
`Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement` by applying the
central-character reduction `sigmaEllipticTwistedTraceCentralCharacterReduction` to the proof
`sigmaTwistedTraceGlobalization` of
`Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement`. -/

universe uF uE uR uW

namespace Langlands.TraceFormula

/-- **Twisted trace globalization with fixed central character** (Henniart–Lemaire 2011,
II.6.16; Arthur–Clozel 1989, Chapter 1, Lemma 2.5 and §6.3, in the Library's formulation). -/
theorem sigmaEllipticTwistedTraceGlobalization :
    SigmaEllipticTwistedTraceGlobalizationStatement.{uF, uE, uR, uW} :=
  sigmaEllipticTwistedTraceCentralCharacterReduction.{uF, uE, uR, uW}
    sigmaTwistedTraceGlobalization.{uF, uE, uR, uW}

end Langlands.TraceFormula
