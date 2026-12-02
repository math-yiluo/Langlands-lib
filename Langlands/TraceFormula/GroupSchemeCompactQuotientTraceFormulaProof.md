# The trace formula on a compact actual adelic quotient

`Langlands.TraceFormula.groupSchemeCompactQuotientTraceFormula` proves
`GroupSchemeCompactQuotientTraceFormulaStatement.{u}`. Write \(H=G(\mathbb A_F)^1\)
for the norm-one group, \(\Gamma\) for the rational subgroup in \(H\), and \(f^1\)
for the positive-center average of the convolution \(f=f_1*f_2\).

## Proof

1. `groupSchemeCompactQuotientL2TraceClass` gives integrability of \(f\) and trace
   class of \(R(f)\) on \(L^2([G])\). `positiveQuotientHomeomorph` transfers
   compactness to \(\Gamma\backslash H\). The continuity and compact support
   lemmas for convolution let `positiveQuotientTraceComparison` apply to \(f\).
   It gives a continuous compactly supported \(f^1\) and identifies the trace of
   \(R(f)\) with that of the trace-class action of \(f^1\) on
   \(L^2(\Gamma\backslash H)\), using the quotient measure compatible with Haar
   measure on \(H\) and counting measure on \(\Gamma\).
2. With the identity automorphism of \(H\), the map on \(\Gamma\backslash H\)
   and the twist operator on its \(L^2\)-space are identities.
   `integrable_twistedKernelDiagonal_and_operatorTrace_eq` therefore expresses
   the trace on \(L^2(\Gamma\backslash H)\) as the integral of the ordinary
   kernel diagonal.
3. `exists_finite_rationalOrbitRepresentatives` chooses pairwise nonconjugate
   representatives \(r_j\) covering every rational conjugacy class with a
   nonzero orbit function for \(f^1\). For each \(r_j\), write \(C_j\) for its
   centralizer in \(H\) and \(D_j=\Gamma\cap C_j\).
   `compactSpace_rationalCentralizer_of_compact` makes \(D_j\backslash C_j\)
   compact, so every compatible measure on it has finite total mass by
   regularity. `exists_isCompact_twistedSupport_of_compactSpace` supplies
   support control on \(\Gamma\backslash H\).
   `hasSum_twistedOrbitalIntegral_of_isCompatible` at the identity
   then gives integrability of the orbit functions and unfolds the diagonal
   integral as a sum of the orbital integrals weighted by the volumes of
   \(D_j\backslash C_j\). This works for each compatible family of measures in
   the statement. The finite index type turns the resulting `HasSum` into the
   required finite sum.
4. On \(L^2([G])\), `isTraceClass_compression` applies to each member of the
   given Hilbert sum. `hilbertSum_trace_hasSum` gives absolute summability of
   the compression traces and identifies their sum with the trace of \(R(f)\).

## Source

J. Arthur, *An introduction to the trace formula* (2005), §1, printed pp. 7–9
(PDF pp. 19–21), gives the kernel and its diagonal trace in (1.1)–(1.2) and the
unfolding into volume-weighted orbital integrals in (1.3)–(1.4). The Lean proof
applies this diagonal and unfolding argument on the norm-one quotient after
averaging over the positive center. Its spectral sum runs over the members
of the supplied decomposition, corresponding to the contributions grouped
by equivalence class in Arthur's (1.3) and (1.5). The measure conventions and
the comparison with Kottwitz's (4.1) are described in the
[statement](GroupSchemeCompactQuotientTraceFormulaStatement.md).

Arthur's chapter is in the registered volume
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
