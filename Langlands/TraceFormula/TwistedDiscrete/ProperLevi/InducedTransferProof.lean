import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferReduction
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransportNormProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.DiscreteTransportProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.LeviSplitCharacterProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferExtensionProof

/-! # Proof of the proper Levi transfer on the completed discrete spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205. The conditional theorem `inducedTransfer_of_sections` is applied to the
proofs of its five hypotheses.
-/

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

/-- Proper Levi transfer gives realized actions on both completed discrete inducing spaces
and, for any two such actions, the unique unitary transfer at every `aθ`. -/
theorem inducedTransfer : InducedTransferStatement :=
  inducedTransfer_of_sections inducedRealization inducedTransportNorm discreteTransport
    leviSplitCharacter transferExtension.{0, 0}

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
