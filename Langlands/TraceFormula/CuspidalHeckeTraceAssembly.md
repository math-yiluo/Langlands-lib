# Local cuspidal trace sums from factored Hecke expansions

`Langlands.TraceFormula.HasCuspidalHeckeTraceComparison` records expansions
of two global trace sums over cuspidal summands with spherical tests
outside a finite set. It includes boundedness and simultaneous complex
conjugation of the Hecke characters, and one scalar for the comparison
for every local test and finite Hecke variation. The selected twisted
summand is isolated by its Hecke characters. Its coefficient factors as
one nonzero constant times the given local twisted trace. Ordinary
summands with the same characters have local trace factors given by
actual cuspidal presentations, distinct cuspidal classes, and a
cofinite Satake comparison with the fixed upper presentation.

`Langlands.TraceFormula.cuspidalHeckeTraceAssembly` proves
`CuspidalHeckeTraceAssemblyStatement`. The Satake comparison gives
arithmetic weak base change for each ordinary member. Given the cyclic
cuspidal fibre theorem, `cyclicCuspidalFiberCardinality` bounds the
number of those members by the extension degree. The factored trace
comparison isolates the chosen twisted summand and compares its local
trace with the weighted sum of ordinary local traces. One enumeration
of the ordinary fibre transports all the presentations and gives a
finite sum with coefficients fixed for the entire test family.

The construction is the spectral step after the uniform trace identity
in Arthur–Clozel (1989), Chapter 1, §6.3, identities (6.2) and (6.5),
printed pp. 55–57. The bound uses Chapter 3, Theorem 3.1, as a premise.
Henniart–Lemaire (2011), II.6.10, printed p. 126, display the
factored comparison and the equality of the outer spherical
characters. The hypotheses record those two spectral inputs for a
supplied family of local tests.
