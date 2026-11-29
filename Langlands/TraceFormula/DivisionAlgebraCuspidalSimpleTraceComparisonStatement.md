# Simple trace comparison for a test with a cuspidal factor

`DivisionAlgebraCuspidalSimpleTraceComparisonStatement` compares the full
canonical automorphic quotient actions of \(G=\mathrm{GL}_n\) and \(G'=A^\times\),
where \(A\) is a central division algebra of dimension \(n^2\) over a number
field \(F\). The quotient for \(H=G,G'\) is \(A_H H(F)\backslash H(\mathbb A_F)\),
with the positive split centre and measure used by
`canonicalIntegratedAction`. The ambient and norm-one groups carry the
Library's choices of `Measure.haar`. On each norm-one group, `canonicalNormOneAverage`
integrates a test over the positive split centre with the Haar measure
normalized by these two measures.

The split test \(f=\sum_j a_j\otimes b_j\) is built with `adelicTestTensor` and
read on group-scheme adelic points via `GeneralLinearGroupPoints.adelicHomeomorph`.
Each \(a_j\) is a smooth compactly supported archimedean test and each \(b_j\)
is a compactly supported locally constant finite adelic test. For each
summand there is a finite place \(w_j\) where the integrals of \(b_j\) along the
two-block unipotent subgroups of positive block sizes vanish after every left
and right translation, for every additive Haar measure on the block
coordinates. There is a common finite place \(v\) where all points in the
topological support of each tensor have regular elliptic component. The test
\(f'\) on the division group satisfies `IsAdelicTestFunction`.

Write \(P(r)\) and \(P'(r')\) for the characteristic polynomial of a rational
matrix and the reduced characteristic polynomial of a rational division-algebra
unit. The geometric hypotheses are those of `DivisionAlgebraSimpleTraceComparisonStatement`.

- The average \(f'^1\) vanishes on norm-one adelic conjugates of each rational
  point \(r'\) with inseparable \(P'(r')\).
- For each regular elliptic rational \(r\) and each rational \(r'\) with
  \(P(r)=P'(r')\), the orbital integrals of \(f^1\) and \(f'^1\) agree for
  compatible choices giving the two rational centralizers equal covolumes.
  The compatibility uses norm-one ambient Haar measures, right-invariant
  centralizer measures finite on compact sets and positive on nonempty open
  sets, and counting measure on the rational centralizers.
- For regular elliptic rational \(r\) such that no element of \(A\) has reduced
  characteristic polynomial \(P(r)\), the orbital integral of \(f^1\) at \(r\)
  vanishes for every compatible choice of the orbital quotient measure and its
  centralizer measure.

The conclusion gives integrability for both ambient Haar measures, trace class
of both canonical actions on the full quotient \(L^2\) spaces, and equality of
their traces.

The statement is derived from the comparison of geometric terms in
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
\(p\)-adiques* (1984), §B.1.a, printed p. 78. Section C.1.c, printed p. 91,
also uses the trace comparison in the global correspondence. The split
expansion uses the simple trace formula and centralizer normalization of
Getz–Hahn, *An Introduction to Automorphic Representations* (2024), §18.4,
printed p. 485, and the cuspidal trace-class input of Theorem 9.1.2, printed
p. 241. `GeneralLinearTensorSimpleTraceFormulaStatement` specifies the
tensor hypotheses. The division side uses the compact quotient expansion of
`DivisionAlgebraCanonicalTraceExpansionStatement`. Under the geometric
hypotheses, the two expansions agree by matching terms of the same
characteristic polynomial.
