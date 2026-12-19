# The separated discrete term as a sum over fixed classes

`Langlands.TraceFormula.TwistedDiscrete.separatedDiscreteTerm` proves
`Langlands.TraceFormula.TwistedDiscrete.SeparatedDiscreteTermStatement` of
[the trace statements](TraceStatement.md), with independent universe parameters
for the group, the Hilbert space and the index type of the discrete term.

Notation as in [the trace statements](TraceStatement.md): $U'$ is
`U.toContinuousLinearEquiv.toContinuousLinearMap`, $Y_W$ is
`summandCompression W Y`, and $D$ is the closure of the supremum of the members of
the set $S$ of isotypic parts, `(⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure`.

## Proof

The implication is
`Langlands.TraceFormula.TwistedDiscrete.separatedDiscreteTerm_of_discreteTwistedTrace`:
from any proof of `DiscreteTwistedTraceStatement` (at the same universes of the group
and of the Hilbert space) it proves `SeparatedDiscreteTermStatement`.

Fix the data of the statement and an index $f$. The hypothesis
`DiscreteTermSeparation I R X U S` of [the definitions](Basic.md), evaluated at $f$,
has two clauses:

- $(X(f)\,U')_D$ is trace class;
- $I(f)=\operatorname{tr}\bigl((X(f)\,U')_D\bigr)+R(f)$.

Rewriting with the second clause and `add_sub_cancel_right` turns the goal into the
`HasSum` of $\operatorname{tr}\bigl((X(f)\,U')_E\bigr)$, over the members $E$ of $S$
with $U(E)=E$, to $\operatorname{tr}\bigl((X(f)\,U')_D\bigr)$. This is the
selected-set clause of `DiscreteTwistedTraceStatement` for the operator $X(f)$, which
lies in the bicommutant of $\rho$ by hypothesis, and the set $S$; its trace-class
hypothesis is the first clause of the separation.

`separatedDiscreteTerm` applies the implication to
`Langlands.TraceFormula.TwistedDiscrete.discreteTwistedTrace` of
[the proof of the discrete twisted trace](DiscreteTwistedTraceProof.md), the Library
proof of `DiscreteTwistedTraceStatement`.

## What the proof does not establish

The separation of the discrete term is a hypothesis of the statement. The proof does
not establish it for any discrete term of a twisted trace formula: the trace-class
property of $(X(f)\,U')_D$ and the identification of the remainder $R$, which collects
the terms of proper Levi subgroups (Mœglin–Waldspurger X.5.1, printed p. 1205) and
the classes of the discrete part outside $S$, are inputs.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1203–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`). The
statement is derived from the action of the twisted operator on the discrete spectrum
there (printed p. 1204); Mœglin–Waldspurger do not write out this computation.
