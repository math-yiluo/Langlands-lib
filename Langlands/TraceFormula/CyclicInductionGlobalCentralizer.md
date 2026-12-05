# Adelic induction and its full centralizer

`adelicInduction` transfers the restriction-of-scalars homomorphism to
group-scheme points through the matrix coordinates on both adelic groups.
`weilAdelicComparison` identifies adelic points of the Weil restriction
over \(K\) with adelic points over \(L\). In these coordinates the
component of an induced point at \(v\) is restriction of scalars through
the base-changed basis at \(v\).

For a rational pair related by restriction of scalars whose target is
regular semisimple, `adelicInductionCentralizerEquiv` identifies the full
adelic centralizers as topological groups. It uses the matrix centralizer
equivalence and the adelic point coordinates. For positive rank,
`positivePointInductionEquiv` identifies the intrinsic positive scalar
groups through their parametrizations by positive reals.
`adelicInduction_positivePointMap` proves that this isomorphism agrees
with adelic induction on the scalar points.

The centralizer comparison comes from the embedding of Henniart–Herb,
§3.1, and is used in their local-to-global comparison, §7.7.
