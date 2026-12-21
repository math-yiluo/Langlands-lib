# The standard square at zero and the compressed traces

`standardAtZero_cocycle` compares two routes from the completed space at
\(Q\) to the one at \(P'\). Each arrow is a bounded map agreeing with
the standard analytic expansions at zero. The composition theorem
`IsStandardAtZero.comp` gives this same agreement for both \(I'B\) and
\(AI\). The original and final presentations are compatible by
`Compatible.trans` along \(Q,P,P'\). Thus `IsStandardAtZero.unique` identifies
the two composites as bounded operators, including on the completion.

`standardAtZeroIndependence` applies `standardAtZeroAction` to the
horizontal map \(A\). It takes the
assertion for the common character twist, combines it with the transfer
identity \(T'A=BT\) and the preceding cocycle, and applies
`weightedTrace_independent`. This transports the trace-class property
and gives the trace equality on the image of the original subspace under
\(A\). The transfer identity is the hypothesis in the trace comparison
clause of `StandardAtZeroIndependenceStatement`.
