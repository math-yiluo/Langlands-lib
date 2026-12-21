import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTerms
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroActionProof

/-! # The standard operators in the proper Levi terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe u

/-- Choose the continued unitary from `Q i` to `P i.1` in each class, preserving
the given transfer and the selection on the twisted `P` representation. -/
theorem standardTerms : StandardTermsStatement.{u} := by
  intro F _ _ G _ _ _ D θ ω a κ levi B ν
  choose I hI using fun i => (standardAtZero (B.Q i) (B.P i.1) (B.compatible i)).2
  have hi (i) := (standardAtZeroAction (B.Q i) (B.P i.1) (B.compatible i)
    (B.ρQ i) (B.ρP i.1) (B.rightQ i) (B.rightP i.1) (I i) (hI i).1).2 B.ξ
  exact ⟨I, hi, fun i => (hI i).1⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
