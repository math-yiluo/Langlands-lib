# Proof of the analytic chamber criterion for traced shifts

`traceChambers` proves `TraceChambersStatement`.

For trace-class \(B\), `tracePair` is the continuous linear functional
\(T\mapsto\operatorname{tr}(TB)\). Linearity follows from the ideal
property and the linearity of the trace on its trace-class domain.
To see continuity at \(T\), use the local bound \(\|T\|+1\) on the
operator norm and convergence on each vector. The result follows from
`operatorTrace_comp_tendsto_of_strong`. Cyclicity identifies the same
functional with \(T\mapsto\operatorname{tr}(BT)\).

Fix a parameter and factor the test locally as \(I=ABC\). The ideal
property gives trace class for \(I\) and \(U_S I\). Cyclicity gives
\[
 \operatorname{tr}(U_S I)=\operatorname{tr}(B C U_S A).
\]
Pairing the analytic composite \(C U_S A\) with \(B\) proves joint
analyticity of the chamber trace.

When \(\Lambda(v)=0\), the transition for adjacent chambers is equal
at \(x\) and \(x+\Lambda\). Evaluating this equality on the image of a
vector under \(N_{S'}(x+\Lambda)\) gives equality of the two shifts
by cancellation. Thus the chamber traces match on the wall.
`IsFamilyGerm.of_analytic` now produces a smooth family germ, and
`AnalyticChambers.weight_analytic` gives the weighted limit and real
analyticity. At zero displacement the shift is the identity, so
`LeviWeights.central` gives the ordinary trace in the central case.
