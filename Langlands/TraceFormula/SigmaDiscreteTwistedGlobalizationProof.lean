import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction
import Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationProof
import Langlands.BaseChange.GenericSigmaEllipticDiscreteProof
import Langlands.BaseChange.TwistedCuspidalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedPaleyWienerLeviReduction
import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerReduction
import Langlands.BaseChange.TwistedLeviJacquetDescentAssembly
import Langlands.BaseChange.TwistedLeviJacquetTraceRealizationReduction
import Langlands.BaseChange.TwistedJacquetTraceRealizationProof
import Langlands.BaseChange.TwistedLeviJacquetMackeyProof

/-!
# Proof of the twisted globalization of a σ-discrete series

`sigmaDiscreteTwistedGlobalization` proves
`Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationStatement` (Henniart–Lemaire 2011,
II.6.16; Arthur–Clozel 1989, Chapter 1, Lemma 2.5 and §6.3) at all four universe parameters.
It applies the reduction `sigmaDiscreteTwistedGlobalizationReduction` to the twisted trace
globalization with fixed central character, to the existence of twisted cuspidal
pseudo-coefficients, and to the σ-discreteness of generic σ-elliptic representations. The
second of these is assembled here from the twisted trace Paley–Wiener theorem, which follows
from the Jacquet trace realization and the Mackey relations on Levi products. See the paired
Markdown.
-/

namespace Langlands.TraceFormula

universe uF uE uR uW

open Langlands.BaseChange Langlands.BaseChange.TwistedLeviPaleyWiener

/-- **Twisted globalization of a σ-discrete series** (Henniart–Lemaire 2011, II.6.16;
Arthur–Clozel 1989, Chapter 1, Lemma 2.5 and §6.3 (b), in the Library's formulation): a
σ-discrete series of `GL_n(F_v ⊗_F E)` is the component at the place `w` above `v` of a σ-stable
cuspidal automorphic representation of `GL_n(𝔸_E)` with unitary central character that is
supercuspidal at all places above two split places `v₁` and `v₂`. -/
theorem sigmaDiscreteTwistedGlobalization :
    SigmaDiscreteTwistedGlobalizationStatement.{uF, uE, uR, uW} :=
  -- The relative Jacquet trace realization on Levi products (Rogawski 1988, Proposition 7.1).
  have hRealize : TwistedLeviJacquetTraceRealizationStatement.{uF, max uF uE, uR} :=
    twistedLeviJacquetTraceRealization_of_single twistedJacquetTraceRealization
  -- The Mackey relations on Levi products (Rogawski 1988, Lemma 8.2 and §9).
  have hMackey : TwistedLeviJacquetMackeyStatement.{uF, max uF uE, uR} :=
    twistedLeviJacquetMackey
  -- The twisted trace Paley–Wiener theorem (Rogawski 1988, Proposition 11.2).
  have hPW : TwistedTracePaleyWienerStatement.{uF, max uF uE, uR} :=
    twistedTracePaleyWiener_of_jacquetDescent_discrete
      (twistedLeviJacquetDescent_of_prerequisites hRealize hMackey)
      (twistedLeviDiscretePaleyWiener_of_jacquet_prerequisites hRealize hMackey)
  sigmaDiscreteTwistedGlobalizationReduction.{uF, uE, uR, uW}
    sigmaEllipticTwistedTraceGlobalization.{uF, uE, uR, uW}
    (twistedCuspidalPseudoCoefficientExistenceReduction.{uF, max uF uE, uR} hPW
      properInducedVanishingOrbital.{uF, max uF uE, uR}
      twistedCharacterLocalIntegrability.{uF, max uF uE, uR})
    genericSigmaEllipticDiscrete.{uF, max uF uE, uE}

end Langlands.TraceFormula
