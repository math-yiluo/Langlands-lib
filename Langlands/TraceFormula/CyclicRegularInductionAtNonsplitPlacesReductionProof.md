# Reduction for cyclic induction at two non-split places

`cyclicRegularInductionAtNonsplitPlacesReduction` proves
`CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW}`
with independent universes for the two fields and the two representation spaces.
It adapts the elliptic-test nonvanishing argument of Henniart and Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)* (1995),
§8.12, printed p. 178, to the finite spectral sum for the given cuspidal class.

The proof applies `cyclicRegularInductionAtNonsplitPlacesReduction_of_traceIdentity`
to `cyclicRegularInductionAtNonsplitPlacesTraceIdentity` at those universes.
The trace identity uses the fundamental lemma, cusp-form matching and the
nonvanishing lift. Evaluating it on matched elliptic tests at the second
non-split place gives a nonzero sum of traces on the \(F\)-side. The spectral
family in that sum therefore contains a cuspidal class weakly induced from the
given class over \(E\).
