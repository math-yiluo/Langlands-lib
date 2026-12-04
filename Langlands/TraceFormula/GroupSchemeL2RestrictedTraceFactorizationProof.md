# Restricted tensor product trace factorization on an irreducible canonical L² summand

The theorem `Langlands.TraceFormula.groupSchemeL2RestrictedTraceFactorization` proves
`Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`.
The proof applies `Langlands.TraceFormula.groupSchemeL2RestrictedTraceFactorizationReduction`
to its three inputs at universe `0`. The reduction establishes the ten clauses of the target
statement, including a single positive Haar scale for every test covered by the trace
identity.
[Reduction](GroupSchemeL2RestrictedTraceFactorizationReduction.md) ·
[Target statement](GroupSchemeL2RestrictedTraceFactorizationStatement.md)

- `Langlands.finitePlaceFactorOccurrence` supplies the occurrence of an irreducible admissible
  representation at each finite place.
  [Finite-place occurrence](../Representation/Unitary/FinitePlaceFactorOccurrenceProof.md)
- `Langlands.infiniteFactorOccurrence` supplies the occurrence of a closed irreducible
  invariant subspace for the archimedean factor.
  [Archimedean occurrence](../Representation/Unitary/InfiniteFactorOccurrenceProof.md)
- `Langlands.Hecke.integralFamilyCornerCommutativity` supplies the commutativity of the Hecke
  corners of an integral family of compact open subgroups at almost all finite places.
  [Hecke corner commutativity](../Representation/Hecke/IntegralFamilyCornerCommutativityProof.md)
