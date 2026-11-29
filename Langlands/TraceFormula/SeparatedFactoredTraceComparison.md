# Factored trace comparison on a Hecke character fibre

`Langlands.TraceFormula.separatedFactoredTraceComparison` proves
`Langlands.TraceFormula.SeparatedFactoredTraceComparisonStatement`. The inputs
are an index set of local test pairs, families of Hecke characters on the
twisted and ordinary summands, and a comparison of the two trace sums for
every local pair and every finite choice of Hecke tests. The scalar relating
the two global sums is fixed. At each place the characters are bounded on
each test by a common bound, and complex conjugation of the characters is
realized by a common test.

The selected twisted index must be the only twisted index with its family
of characters. Its summand coefficient is a nonzero constant times its local
trace. Each ordinary index with that family has a summand coefficient given
by a fixed constant times its local trace. For every local pair, the theorem
gives a convergent sum of the corresponding ordinary local traces equal to
the selected twisted local trace. Each coefficient is the ordinary constant
times the global comparison scalar divided by the nonzero twisted constant.

The proof applies `boundedCharacterTraceComparison` at each test pair.
The twisted fibre sum reduces to the selected summand. The comparison for
the empty finite set of Hecke tests gives summability on the ordinary side,
which restricts to the ordinary fibre. Scaling that convergent sum gives
the local trace identity. The separate lemma `exists_fin_trace_reindex`
enumerates a finite ordinary index set by `Fin k` with one equivalence for
all local test pairs.

The statement formalizes the separation and division of fixed factors in
Arthur–Clozel (1989), Chapter 1, §6.3, identities (6.2) and (6.5), printed
pp. 55–57. Henniart–Lemaire (2011), II.6.6, printed pp. 122–123, and
II.6.10, equations (1)–(3), printed p. 126, give the comparison with the
local factors displayed and the right-hand sum over matching unramified
Hecke eigenvalues.
