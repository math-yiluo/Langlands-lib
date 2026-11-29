# Uniform trace comparison with elliptic support at a base place

`UniformBasePlaceConcordantConvolutionTraceStatement` derives a uniform
trace comparison from `GeneralLinearBaseChangeGlobalMatchingStatement`
and `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`. The
groups are `GL_n` over a number field `K` and its base change to a
cyclic extension `L/K` viewed by Weil restriction. The central split
torus on the Weil side is the image of the central split torus on the
`GL_n` side under the Weil unit, and is fixed by the twist. Each side
uses the positive rational quotient and the prescribed Haar measures.

Fix a finite set of places containing the infinite places, Haar
measures at those places and concordance of the normalized units
outside them. There is one positive real constant for these data.
For every locally concordant factorizable pair of convolutions,
assume the two Hilbert–Schmidt conditions and the radical integral
vanishing condition on the second factors on both sides. The topological
support of the upper convolution projects to σ-elliptic elements at a
finite place of `K`, and the topological support of the ordinary
convolution projects to regular elliptic elements at the same place.
Both ambient integrated operators are trace class and have cuspidal
image. The trace of the upper operator composed with the quotient
twist is the positive constant times the trace of the ordinary
operator.

`uniformBasePlaceConcordantConvolutionTrace` first chooses the
constant from global matching, before taking the two functions. A
finite place of `L` above the specified base place can be used to
specialize the matching hypotheses. The hypothesis for associated
norms follows from the ordinary ellipticity disjunct of global
matching. The off-norm hypothesis passes unchanged. The base-place
comparison gives the integrability witnesses, trace class and trace
identity. Proof irrelevance identifies the twist built by the
comparison with the supplied quotient twist. On each side, the
operator of the convolution is the composition of the integrated
operators of its factors. `groupSchemeCuspidalImage` gives cuspidal
image for the second operator and the first operator preserves that
space. This is the range argument of `cuspidalCompressionTraceOfConvolution`
in the module `UniformConcordantConvolutionTrace`, applied here to the two
ambient operators before spectral expansion.

This derives the base-place version of the trace comparison for
associated test functions in Arthur–Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (1989), Chapter
1, formulas (4.4)–(4.7), printed pp. 43–44 (PDF pp. 57–58). The
support formulation agrees with Henniart–Lemaire, *Changement de base
et induction automorphe pour GLₙ en caractéristique non nulle* (2011),
II.6.4–II.6.6, printed pp. 120–123 (PDF pp. 128–131). The base-place
comparison supplies the arithmetic and geometric argument for number
fields. The present result composes it with global matching and
records the operator properties used by the spectral expansion.
