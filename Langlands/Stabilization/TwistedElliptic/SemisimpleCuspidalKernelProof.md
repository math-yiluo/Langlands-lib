# Trace class for a semisimple cuspidal kernel

`semisimpleCuspidalKernel` proves `SemisimpleCuspidalKernelStatement`.
The argument combines the Library's cuspidal image and spectral results
with transfer to the specified fundamental domain.

## The operator on the automorphic quotient

First work with the positive rational quotient for a connected reductive
group, using a central split torus with injective, finite-index restriction
on rational characters. Use the Library's Haar measure on the adelic group
and the compatible positive rational quotient measure. Let $R$ be the
integrated right action of the test $f$, and let $R_c$ be the corresponding
action on the closed almost-everywhere cuspidal subspace $S$. Write $P$ for
the orthogonal projection onto $S$ and $j$ for the inclusion.

Compact support and continuity give integrability. The two-sided translated
radical integral hypothesis is exactly the vanishing used by
`TraceFormula.groupSchemeCuspidalImage`, so $Rv$ belongs to $S$ for every
$v$. Equivariance of the projection for the integrated action gives
$R_cPv=PRv$. As $jPRv=Rv$, we have $R=jR_cP$. The smooth-test clause of
`groupSchemeFullAEL2CuspidalSpectral` gives trace class of $R_c$.
`isTraceClass_sandwich` now applies to $R$.

To identify the operator pointwise, joint continuity of $(q,g)\mapsto qg$
follows by pulling back along the open quotient map on the first factor.
Right translation preserves the quotient measure, and its pullback on
$L^2$ agrees almost everywhere with composition on representatives. Thus
`integratedTranslationPointwise` gives both integrability on almost every
slice and the pointwise integral formula for each vector.

## Semisimple specialization

Take the split torus on the empty index set. Its adelic points form a
singleton, so its positive image contributes only the identity to the
subgroup defining the quotient. Its characters are trivial by uniqueness
of maps out of this torus. Semisimplicity also makes the ambient rational
character group trivial by `IsSemisimple.subsingleton_rationalCharacters`.
This verifies both conditions on character restriction.

The norm-one Haar measure is right invariant by `normOneHaarRightInvariant`.
The adelic modular character of the connected reductive group is trivial,
so the supplied Haar measure $m$ is right invariant too. The positive rational
quotient measure satisfies the Weil formula by
`positiveRationalQuotientHaarMeasure_isCompatible`. Applying
`Analysis.traceClass_domain_of_quotient` to the discrete rational image
now proves trace class with the kernel $\sum_\gamma f(x^{-1}\gamma y)$
and integration against $m|_D$. This allows every fundamental domain and
Haar normalization in the statement.
