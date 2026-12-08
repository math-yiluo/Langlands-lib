# A Galois-invariant selector at the distinguished completion

Fix a characteristic-zero cyclic local extension \(E/F\) with the cyclic
induction transfer data, a bicontinuous isomorphism of \(E\) with a finite
completion, and Haar measure on the completed general linear group.
`cyclicInductionDistinguishedSelectionTest` gives a Galois-invariant,
transfer-compatible test on \(\mathrm{GL}_{r+1}(E)\) with nonzero trace on
the prescribed admissible irreducible square-integrable representation.
The test on the completion has a nonempty open set of nonzero orbital
integrals for all compatible ambient Haar, centralizer Haar and quotient
measures. A nonzero trace there on an admissible generic unitarizable
representation implies that some conjugate of its pullback to \(E\) is
equivalent to a unitary unramified determinant twist of the reference.

The proof applies `localDeterminantUnitSelectorOfCompletion` with the
Haar measure transported back to \(E\), then applies
`cyclicInductionGaloisSelectionTest`. It sends the open orbital
nonvanishing set to the completion by the induced group isomorphism
and uses the corresponding isomorphisms of the centralizers and their
orbit quotients. The local trace on the completion is the trace on
the pulled-back representation on \(E\). Genericity and unitarizability
transport with the representation, so the spectral implication for the
Galois average applies.

This is the completion-coordinate version of selection by the
distinguished-place pseudo-coefficient in Henniart–Herb, §§8.3–8.7.
