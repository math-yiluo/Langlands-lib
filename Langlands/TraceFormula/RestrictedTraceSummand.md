# Local factors for a summand of the canonical quotient `L²`

`RestrictedTraceSummand` records the local data of
`GroupSchemeL2RestrictedTraceFactorizationStatement` for one closed invariant
subspace of the canonical quotient. It keeps the finite and archimedean
occurrence and isotypy properties attached to the representations in the trace
factorization. At a finite place with a fixed line, the chosen Hecke character
is the scalar on both the local line and the smooth fixed vectors of the
summand.

`nonempty_restrictedTraceSummand` unpacks the factorization statement, chooses
the characters at the places with fixed lines, and records their action, bound
and star compatibility using the same choices.
