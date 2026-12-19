import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof

/-! # The separated discrete term as a sum over fixed classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1206. Once a discrete term `I` is separated along the closed span of a set
`S` of isotypic parts with remainder `R` (`DiscreteTermSeparation`), the difference
`I f - R f` is the trace of the compression of `X f U` to that span, and the selected-set
clause of `DiscreteTwistedTraceStatement` expands this trace as the unconditional sum over
the members of `S` fixed by the twist.

* `separatedDiscreteTerm_of_discreteTwistedTrace`: `DiscreteTwistedTraceStatement` implies
  `SeparatedDiscreteTermStatement`.
* `separatedDiscreteTerm`: `SeparatedDiscreteTermStatement`, from the Library proof
  `discreteTwistedTrace`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uH uI

/-- The selected-set clause of `DiscreteTwistedTraceStatement` and the two clauses of
`DiscreteTermSeparation` give `SeparatedDiscreteTermStatement`. -/
theorem separatedDiscreteTerm_of_discreteTwistedTrace
    (h : DiscreteTwistedTraceStatement.{uG, uH}) :
    SeparatedDiscreteTermStatement.{uG, uH, uI} := by
  intro G _ H _ _ _ ρ hρ θ ω U hU ι I R X hX S hsep f
  obtain ⟨htc, hI⟩ := hsep f
  rw [hI, add_sub_cancel_right]
  exact (h ρ hρ θ ω U hU (X f) (hX f)).2 S htc

/-- **The separated discrete term.** Subtracting the remainder of a separated discrete term
gives the unconditional sum, over the selected isotypic parts fixed by the twist, of the traces
of the compressions of `X f U`. -/
theorem separatedDiscreteTerm : SeparatedDiscreteTermStatement.{uG, uH, uI} :=
  separatedDiscreteTerm_of_discreteTwistedTrace discreteTwistedTrace.{uG, uH}

end Langlands.TraceFormula.TwistedDiscrete
