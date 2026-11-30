# Proof of the simple trace comparison with a cuspidal factor

`divisionAlgebraCuspidalSimpleTraceComparison` proves
`DivisionAlgebraCuspidalSimpleTraceComparisonStatement`. The proof compares
the finite geometric expansions of the two operators using the
characteristic polynomials of rational representatives.

The rank \(n\) is positive because it is the reduced degree of the
division algebra. At the canonical split component the tensor simple
trace formula gives integrability of the split test, trace class of its
action and the finite regular elliptic expansion. The proof supplies
`parabolicDynamic` and `generalLinearTensorCuspidalHilbertSchmidt_of_pos`
and uses `generalLinearRadicalIntegralVanishing` to pass from local
block-unipotent vanishing to the input of `generalLinearSimpleTraceFormula`.
The isometry in `splitComponentL2Equiv_integratedAction` intertwines the
positive quotient action with the canonical action. Trace cyclicity
transfers trace class and preserves the trace.
`intrinsicPositiveHaarMeasure_eq` identifies the two norm-one averages.

On the division side continuity and compact support give integrability,
and `divisionAlgebraCanonicalTraceExpansion` gives trace class and the
compact quotient expansion. Rational norm-one representatives are read
as rational points using `rationalNormOneEquiv`. On the split side,
separability and irreducibility of the local characteristic polynomial
descend to the number field. On the division side, a nonzero orbit
value and the inseparable vanishing hypothesis imply separability.
The conjugacy lemmas in `DivisionAlgebraRationalConjugacy` show that
the characteristic polynomials distinguish the representatives within
each group.

The rational centralizer quotients are compact, and
`exists_unitCovolume_geometricMeasures` allows covolume one on both
sides. The comparison hypothesis then identifies the weighted terms
for matching polynomials. Each nonzero split term has a corresponding
element of the division algebra by unmatched vanishing. Its reduced
polynomial has nonzero constant coefficient, so it is a unit. In the
other direction `exists_corresponds` supplies a regular elliptic
rational matrix for a separable division representative. The covering
properties of the two trace formulas give representatives of the
matching classes whenever the matching terms are nonzero. Conjugacy
preserves the weighted terms, and `sum_eq_of_nonzero_matches` reindexes
the two finite sums to give the trace equality. This implements the
geometric comparison in Deligne–Kazhdan–Vignéras (1984), §B.1.a, in the
compatible measure convention of Getz–Hahn (2024), §18.4.
