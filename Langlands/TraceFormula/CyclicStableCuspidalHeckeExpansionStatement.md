# Hecke-weighted expansions for the stable cuspidal comparison

`Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionStatement` takes
the number fields, stable cuspidal presentation and three finite places
of `CyclicStableCuspidalSpectralComparisonStatement` in extension degree
at least two. The upper local representation is the pullback of the
given component at the unique upper place to the completed tensor
algebra, using the corresponding component of `finiteTensorMap`.

The conclusion supplies admissibility of that pullback, a σ-intertwiner
and Haar measures on the lower and upper groups at the distinguished
place. The local test family is `RegularNormConcordantPair` for those
measures. Its members are pairs of Schwartz–Bruhat functions that are
concordant, regularly supported on both sides and supported on norm
determinants on the lower side. The statement asks for one
`HasCuspidalHeckeTraceComparison` for all these pairs, with the twist of
the given upper component as its selected local trace.

The Hecke comparison records uniform trace sums under finite spherical
variation, isolation of the chosen twisted summand, and trace
factorizations with fixed factors at the other places. On the matching
ordinary fibre the factors come from actual cuspidal presentations,
with the cofinite Satake comparison against the given upper
presentation. The chosen twisted factor at the other places is
nonzero.

This formulation records the spectral data used to pass from the
comparison of trace formulas to the sum in Arthur–Clozel (1989),
Chapter 1, §6.3, identities (6.2) and (6.5), printed pp. 55–57.
Henniart–Lemaire (2011), II.6.6 and II.6.10, printed pp. 122–123 and
126, give the uniform comparison with local factors and the
unramified Hecke variation. The statement uses the Library's actual
number-field presentations and its local concordance on compact tests.
