# Uniform cuspidal trace comparison for adelic smoothing moments

`UniformConcordantSmoothingMomentsStatement` is an implication of the form

```
GeneralLinearBaseChangeGlobalMatchingStatement →
GeneralLinearBaseChangeTraceComparisonStatement → …
```

whose conclusion compares smoothing moments on the cuspidal subspaces for
`W = Res_{L/K} GL_n` and `G = GL_n` over an extension of number fields
`L/K` with a `K`-algebra automorphism `σ` of `L` such that
`IsCyclicAlgebra σ l`. The two hypotheses are propositions of the Library:
global matching of orbital integrals from local concordance, and the
comparison of the simple trace formulas. This module proves neither; the
second is the Library theorem `generalLinearBaseChangeTraceComparison`.
The theorem `uniformConcordantSmoothingMoments` proves the implication.

The central and measure data are those of
`UniformConcordantConvolutionTraceStatement`. A common split torus maps
centrally to `G` and `W` with injective, finite-index pullbacks on rational
characters. Its map into `W` factors through the Weil unit and is fixed by
the Galois automorphism. The cuspidal spaces use parabolic dynamics and
connected reductivity. The norm-one Haar measures are right invariant.
The local data consist of Haar measures at a finite set `S` containing
all infinite places and concordance of the volume-one unit tests outside
`S` for the corresponding Haar measures. The quotient twist `J` uses
preservation of the positive rational subgroup and of the quotient measure.

On each side the split product of the infinite and finite Haar measures
gives the adelic `Measure.haar`. Fix a continuous compactly supported
infinite factor and a compact open finite level. The initial infinite
factor times the normalized level indicator gives the level action `T` on
the cuspidal subspace. Both level actions are assumed trace class. On the
`W` side the Galois automorphism preserves the adelic Haar measure and this
level test, so `J` commutes with the corresponding action on the full
quotient.

For a finite test bi-invariant at the chosen level, the adelic test at
index `k` has the infinite factor's `(k+1)`-fold convolution and the same
finite factor. At index `k` the test must have zero integrals on all
two-sided translates of the radicals of proper rational parabolics. At
index `k+1` the tests must factor with continuous compactly supported
concordant factors at `S` and unit factors elsewhere. The ordinary support
must project to regular elliptic elements at a finite place of `K`, and
the norm of the twisted support must have a regular elliptic projection at
a finite place of `L`.

Write `T_W` and `T_G` for the cuspidal level actions, `Q_W(g_W,0)` for
the quotient action of the index-zero test on the `W` side, and `R_G(g_G,0)`
for its ordinary cuspidal counterpart. The proposition gives one positive
real scalar `c` for all finite tests, indices and local factors satisfying
the conditions. With `P_W` and `ι_W` the cuspidal projection and inclusion,
the identity is

\[
\operatorname{tr}\bigl(P_W Q_W(g_W,0) J \iota_W\, T_W^{k+1}\bigr)
  = c\,\operatorname{tr}\bigl(R_G(g_G,0)\, T_G^{k+1}\bigr).
\]

At \(k=0\) the conclusion also gives the identity with a single \(T_W\)
and \(T_G\) on the respective sides, using the same scalar \(c\).

## Implemented proof

The proof chooses `c` using `uniformConcordantConvolutionTrace` before
introducing the finite tests or the index. The two compact tests on each
side are the level test and the weight at index `k`.
`adelicConvolutionSmoothingMoments` gives the Hilbert–Schmidt properties and
the two operator identities linking their convolution to the moments.
`adelicSmoothingConvolution` identifies the convolved function with the
weight at index `k+1`, transferring its ellipticity and local
factorization to the convolution comparison. The second factor carries
the vanishing radical integrals. Commutation of the level action with `J`
allows the compressed operator identity to be applied on the twisted side.
The ordinary identity and the compressed identity turn the convolution
trace equality into the displayed moment equality. At index zero the
first power of each level operator is the operator itself. Applying this
equality inside the trace gives the specialization used in calibration.

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, §4, printed pp. 43–45, especially
(4.4)–(4.10), compare the traces of locally associated tests and use the
resulting cuspidal trace equalities in spectral separation. The Lean
argument specializes the comparison of convolutions to tests with a fixed
finite level and variable powers of archimedean smoothing.
