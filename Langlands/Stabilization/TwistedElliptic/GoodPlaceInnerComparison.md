# Local identification from the given inner twist

`GoodPlaceInnerComparisonStatement` concerns a number field $F$, an affine
group scheme $A$ over $F$, and a presentation $Q$ of $A$ as an inner form
of a quasi-split model $A_0$. For all but finitely many finite places $v$,
it asks for a topological group isomorphism
$$i\colon A(F_v) \longrightarrow A_0(F_v)$$
satisfying `IsInnerPlaceComparison Q v i`.

This predicate requires the pullback of the adjoint discrepancy cocycle of
$Q$ to be trivial. On writing $e$ for the isomorphism from $(A_0)_{F_v}$ to
$A_{F_v}$ furnished by `QuasiSplitInnerForm.baseChangeIsoOfTrivial`, it also
requires
$$e(F_v)(c_0(i(x))) = c_A(x)$$
for every $x\in A(F_v)$. Here $c_A$ and $c_0$ are the point identifications
`affinePointsBaseChangeMulEquiv` between points over $F_v$ and points of the
corresponding base change. The convention for $i$ agrees with
`GoodPlaceTraceComparisonStatement`, where local functions on $A(F_v)$ are
transported to the model by precomposition with $i^{-1}$.

This is an internal application of the almost-everywhere existence of local
points on reductive torsors. The relevant torsor is the one attached to the
adjoint discrepancy cocycle. Specifying the descended map records the inner
identification used for comparing conjugacy classes. The statement imposes
no compatibility with integral models, Haar measures or test functions.
