# Character-weighted cuspidal trace expansion for general linear groups

Let \(M\) be multiplication by a continuous unitary character on the positive
rational quotient of adelic \(\mathrm{GL}_n\), with the triviality hypotheses of
`groupSchemeCuspidalCharacterMultiplier`. The restriction \(M_0\) acts on the
full cuspidal submodule. `GeneralLinearCharacterCuspidalSpectra` describes a
Hilbert sum of closed irreducible cuspidal submodules and a permutation
\(\tau\) sending each summand to its image under \(M_0\).
`nonempty_generalLinearCharacterCuspidalSpectra` constructs such a sum using
cuspidal compactness, multiplicity one, and
`hilbertSumCharacterTwistPermutation` with the inverse character.

`GeneralLinearCharacterCuspidalTraceExpansionStatement` concerns an
integrable test with trace-class integrated right action \(R(f)\) and
cuspidal image. The operator \(R_{\mathrm{cusp}}(f)M_0\) has the trace of
\(R(f)M\). Every compression to a summand is trace class, and the sum of
the norms of their traces is finite. The sum of their traces over
\(\tau\)-fixed summands equals the ambient weighted trace.

The proof uses the compression identity on the full cuspidal submodule.
The integrated right action preserves each closed invariant summand because
its Bochner integrand lies in that summand. Consequently
`twisted_compression_hilbertSum_trace` applies to the actual multiplier
and its permutation.

This supplies the fixed cuspidal index sum for the determinant-weighted
spectral side in Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, §8.10.
