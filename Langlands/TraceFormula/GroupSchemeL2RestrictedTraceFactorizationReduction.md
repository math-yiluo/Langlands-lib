# Restricted tensor product trace factorization from its three local inputs: proof

Module `Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationReduction`.

`groupSchemeL2RestrictedTraceFactorizationReduction` proves
`GroupSchemeL2RestrictedTraceFactorizationReductionStatement`: assuming
`Langlands.FinitePlaceFactorOccurrenceStatement`, `Langlands.InfiniteFactorOccurrenceStatement`
and `Langlands.Hecke.IntegralFamilyCornerCommutativityStatement` (in the universes `0`), every
irreducible summand `P` of the canonical `L²([G])` has the ten properties of
`GroupSchemeL2RestrictedTraceFactorizationStatement`.

## The proof

The statement `GroupSchemeL2ExactRestrictedTraceFactorizationStatement` has the same hypotheses
and data as `GroupSchemeL2RestrictedTraceFactorizationStatement`, and its conclusion consists of
the same ten clauses with two more conditions on the constant `c` of the trace formula:
`μp p (U p) = 1` for `p ∉ Ebad`, and the volume identity for `Measure.haar`. The proof applies
`groupSchemeL2ExactRestrictedTraceFactorizationReduction` (module
`Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReduction`) to the three
hypotheses and to the data, and keeps the local factors, `Ebad`, the ten clauses and the
constant `c`, dropping the two additional conditions.

The construction of the local factors, of `Ebad` and of `c`, and the sources (Flath's
restricted tensor product theorem and its form in Getz–Hahn), are described on the page of that
module.
