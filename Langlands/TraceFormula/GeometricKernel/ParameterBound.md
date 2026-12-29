# Uniform support on the real centralizer parameter space

Let \(C\) be the norm-one twisted centralizer of a strongly regular rational
point, \(\Delta\) its rational subgroup and \(E\) its real logarithmic
parameter space. `rationalCentralizerLog` sends the class of \(a\) in
\(\Delta\backslash C\) to \(\ell(a)\) in \(E\). This is continuous by the
quotient topology, since the continuous logarithm vanishes on \(\Delta\).

The following bounds are internal consequences of flag reduction. For
sufficiently deep \(p\), fix the regular point, its model, and a compact set
\(X\) of outer arguments in the norm-one group. Then
`parameterDensity_compact_bound` gives a compact \(K\subset E\) containing
the support of the signed density and a pointwise bound \(B\) on its norm.
Both work for every \(x\in X\), every torus section and every circle
character. The depth threshold precedes all these choices.

Indeed, apply `FlagReduction.centralizer_compact_bound` to the trivial
character, using the compact image of \(X\) under twisted conjugation of the
point. At a parameter \(v\), the norm is unchanged on removing the character
factor. Thus a nonzero value places the rational class of the section at
\(v\) in the compact set supplied by reduction. Its image under
`rationalCentralizerLog` is \(v\). Taking the image of that entire compact
set gives \(K\) independently of the section.

For a continuous character the density is measurable by composition with
the continuous section. `parameterDensity_integrable_bound` proves absolute
integrability for every Borel measure on \(E\) finite on compact sets.
Restricting to \(K\) and applying the pointwise estimate bounds the integral
of the norm by \(B\,\mu(K)\). These estimates concern the signed sum as a
whole and do not require its individual cone terms to be integrable on \(E\).
