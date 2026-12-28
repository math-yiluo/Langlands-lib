# Matching relative chamber families to selected global sections

In the passage from (3.14) to (3.15) in Arthur, *A Stable Trace
Formula I*, §3, pp. 48–49, a local trace on a branch of the global
induced representation has to give a local weighted character. This
module proves that comparison from hypotheses about group actions
and unweighted intertwining operators.

For \(M\le K\le N\) and a spherical label \(\sigma\) of \(M\), let
\(\xi\) be a twist relative to \(K\), and \(\psi\) a twist of \(K\)
relative to \(N\). The global section space is taken at the joined
twist \(\omega\). `ParabolicFactorization.LocalRealization` requires
closedness of the central domain and the following almost everywhere
identifications.

* At twists of \(M\) relative to \(N\), the chamber comparison on
  sections is realized by intertwiners, and the outside fixed space
  decomposes orthogonally with the prescribed local constituent multiset.
* For \(K<N\) and almost every \(\xi\), at almost every \(\psi\)
  the action of the local chamber family for the branch at \(\xi\)
  is unitarily identified with the action on the outside fixed space.
  Its unweighted operators agree near zero with the normalized
  operators in refining chambers, as specified by `InStages`.

The ordinary model follows by the almost everywhere singleton
property of the constituent multiset and the normalization at zero.
For proper pairs `InStages.compresses` compares the actions directly
on the local height domain. The matrix coefficients of the integrated
action are quotient integrals. Compatibility of measures at the level
and localization identify them with matrix coefficients of the lifted
global test. Transport of the chamber limit identifies the weights.
This gives compression with any complex scalar multiplying the local
action. `relative` pulls almost everywhere regularity back along
orthogonal addition and proves this compression simultaneously for
all scalars and level tests.

`compress` uses the Fourier transform factor of the height extension
as scalar and its integral one. `integral` then identifies the integral
in \(\psi\) of the local trace on sections with the weighted character
at the branch at \(\xi\), for almost every \(\xi\). This includes the
ordinary character when \(K=N\). If a splitting of the ambient height
is given, `models` also constructs the full group models for the
product extension. The integral comparison itself needs no such
splitting. It presupposes the relative integrability in `LocalSpectrum`
and the stated realization and measure hypotheses.
