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
positive quotient action with the canonical action. For intertwined
operators on two Hilbert spaces, `traceClass_trace_of_intertwines` applies
trace cyclicity to the isometry and its inverse. This transfers trace
class and preserves the trace.
`intrinsicPositiveHaarMeasure_eq` identifies the two norm-one averages.

On the division side continuity and compact support give integrability,
and `divisionAlgebraCanonicalTraceExpansion` gives trace class and the
compact quotient expansion. Throughout the proof the unit group scheme of
the division algebra is written `reductiveGroupScheme hD`. This private
abbreviation returns the group scheme of a reductivity hypothesis, so it
denotes exactly the term of the statement's hypothesis `hD` rather than a
new elaboration of `FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.
The two elaborations differ in proof arguments, and the abbreviation keeps
every division-side term syntactically equal to the statement's. The trace
class and the expansion are read off from
`divisionAlgebraCanonicalTraceExpansion` once, with the expansion's
existential stated as a single flat conjunction. This step and the final
conclusions are matched with the statement's terms by unfolding only
reducible definitions and instances.

Rational norm-one representatives are read
as rational points using `rationalNormOneEquiv`. On the split side,
separability and irreducibility of the local characteristic polynomial
descend to the number field. On the division side the proof works with
the reduced characteristic polynomial of the image under
`finiteAlgebraRationalUnitEquiv`, and `finiteAlgebraRationalUnitEquiv_apply`
shows that it agrees with the statement's polynomial `P'`. A nonzero
orbit value and the inseparable vanishing hypothesis imply separability.
The conjugacy lemmas in `DivisionAlgebraRationalConjugacy` show that
the characteristic polynomials distinguish the representatives within
each group. The proof transports conjugacy through the multiplicative
equivalences that read the rational points as matrices or division units.

The rational centralizer quotients are compact, and
`exists_unitCovolume_geometricMeasures` allows covolume one on both
sides. A term with covolume one equals its orbital integral. The comparison
hypothesis then identifies the weighted terms
for matching polynomials. Each nonzero split term has a corresponding
element of the division algebra by unmatched vanishing. Its reduced
polynomial has nonzero constant coefficient, so it is a unit. In the
other direction `exists_corresponds` supplies a regular elliptic
rational matrix for a separable division representative. The covering
properties of the two trace formulas give representatives of the
matching classes whenever the matching terms are nonzero. Conjugacy
preserves the weighted terms, and `sum_eq_of_nonzero_matches` reindexes
the two finite sums. The private lemma `trace_eq_sum_of_expansion_eq`
evaluates each expansion on the family of representatives, which equals
the expansion's own index family, and `bundledGeometricTraceSum` then
gives the trace equality. This implements the
geometric comparison in Deligne–Kazhdan–Vignéras (1984), §B.1.a, in the
compatible measure convention of Getz–Hahn (2024), §18.4.
