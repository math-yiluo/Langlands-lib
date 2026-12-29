# Proof of the operator normalization comparison

`operatorNormalization` proves `OperatorNormalizationStatement` by testing
norm limits with continuous linear functionals.

First `RankOneTransitions.wall` gives wall agreement of the shifts,
which persists under composition with the outer factors. Analyticity
at zero gives smoothness on a common neighborhood by finiteness. The
canonical multiplier is the canonical family for the constant scalar
chambers one, so it is a smooth family germ by
`AnalyticChambers.canonical`. For a regular base parameter the full
shifts are analytic and equal one at zero. Apply
`IsFamilyGerm.correct_analytic` and `regularNormalization` to obtain
the same smooth germ property for the full shifts times the µ half
shifts. In each case multiplication preserves the hypotheses of
`banachWeight`. That theorem gives norm convergence and identifies
all scalar projections of the limits. The common regular displacement
set is dense, so `limUnder` gives the limits just obtained.

Fix a continuous linear functional \(L\) on the space of operators.
Take scalar chambers \(L(D_S(\Lambda))\), constant in an auxiliary base
parameter. This family is jointly analytic at zero displacement and
has wall agreement. Apply `axisContinuation` to this family and the
given rank-one factors, then evaluate at the original base point.
Since \(L\) commutes with the scalar corrections, the projected regular
and canonical limits are equal. A norming functional of the difference
now gives equality of the operators. This use of an auxiliary parameter
requires analyticity of the original block only in displacement.

In the central case `LeviWeights.central` evaluates each projection in
the empty chamber at zero, where the scalar multiplier is one and the
shift is the identity. Separation again gives the operator identities.
Finally take \(L(T)=\operatorname{tr}(TB)\) using `tracePair`. Cyclicity
gives
\[
 L(Q U_S P)=\operatorname{tr}(U_S P B Q).
\]
The two projected limits give the required scalar weights. Trace class
of the products follows from the ideal property.
