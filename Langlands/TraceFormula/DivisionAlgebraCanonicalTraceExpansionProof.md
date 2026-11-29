# Trace class and the ordinary geometric expansion for division-algebra units

`Langlands.TraceFormula.divisionAlgebraCanonicalTraceExpansion` proves
`Langlands.TraceFormula.DivisionAlgebraCanonicalTraceExpansionStatement`.
Every smooth compactly supported adelic test acts by a trace-class
operator on the canonical automorphic quotient, and its trace is the
ordinary finite geometric expansion of the test's norm-one average.

`compactSpace_divisionAlgebraNormOneRationalQuotient` gives compactness
by applying Springer's compactness theorem to a maximal split torus.
Every split torus in the unit group is central since its weight
idempotents in the division algebra have singleton support. The
argument is given in [DivisionAlgebraCompactQuotient.md](DivisionAlgebraCompactQuotient.md).

`canonicalCompactTraceExpansion` applies the compact-quotient convolution
theorem to the Dixmier–Malliavin factors of the given test. It compares
the canonical integrated action with the action on the norm-one
quotient, using the Haar normalization of `canonicalNormOneAverage`.
Brislawn's kernel-diagonal formula and ordinary orbital unfolding give
the finite sum. The proof details are in
[CanonicalCompactTraceExpansion.md](CanonicalCompactTraceExpansion.md) and
[CompactRationalTraceGeometry.md](CompactRationalTraceGeometry.md).
