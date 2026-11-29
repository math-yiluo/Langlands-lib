# Stable cuspidal spectral comparison from the Hecke expansions

`Langlands.TraceFormula.cyclicStableCuspidalSpectralComparison_of_heckeExpansion`
proves `CyclicStableCuspidalSpectralComparisonHeckeReductionStatement`.
The two premises are the cyclic cuspidal fibre theorem and the uniform
Hecke-weighted spectral expansions on regular norm-determinant test
pairs in extension degree at least two. The conclusion is
`CyclicStableCuspidalSpectralComparisonStatement` at all its universe
parameters.

The cyclic degree is positive. In degree one,
`cyclicStableCuspidalSpectralComparisonDegreeOne` gives the local
comparison by arithmetic transport and the degree-one local character
identity. In higher degree the cyclic algebra condition gives a cyclic
Galois extension. Apply `cuspidalHeckeTraceAssembly` to the local test
family and the twisted distribution supplied by the expansions. It gives
the finite family of lower cusps and one set of coefficients for that
family. Each test pair in the target belongs to
`RegularNormConcordantPair`, so application of the assembled trace
identity gives the target equality with the supplied intertwiner and
Haar measures.

This assembles the comparison in Arthur–Clozel (1989), Chapter 1, §6.3(b),
identity (6.5), printed p. 57, conditional on the specified inputs to
the spectral step.
