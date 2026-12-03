# Norm-supported matched finite tests for the cyclic lift

Let `L/K` be a cyclic extension of number fields of degree `m + 1` with
generator `σ`. Take a finite level containing two distinct places that split
with cyclic shift. The given family of actual lower local realizations is
irreducible and admissible at every finite place and supercuspidal at the two
split places. Both finite Haar measures are normalized at every base place.

`CyclicLiftMatchedFiniteTestsStatement`, proved by `cyclicLiftMatchedFiniteTests`,
constructs a family of matched tests at the level. The first auxiliary carries
the lower and upper cusp-form conditions, with the upper cusp-form place
above the lower one. The second auxiliary carries the lower and grouped
upper elliptic conditions. Every lower test has norm determinants wherever
it is nonzero and has nonzero trace against the prescribed local component.

At the auxiliary places, `cyclicSplitFiniteAuxiliaryTests` supplies a
cusp-form test of trace one and an elliptic test of nonzero trace, with their
matched upper arrays. Every determinant at a split place is a norm, by
`mem_range_tensorNorm_of_bijective` applied to one completed inclusion.
`cyclicPureFiniteNormTest` gives the other local pairs. The theorem combines
them with `exists_matchedFiniteTests_of_localPairs`.

`exists_cyclicLiftMatchedFiniteTests_replace_split` starts with a matched
array with norm-supported lower tests. It replaces one split local pair by
a split matched array and preserves the other pairs. The place is distinct
from the lower cusp-form place, and the new lower test has regular elliptic
support if the place carries that condition. Both cusp-form conditions are
preserved because the upper cusp-form place lies above the lower one. The
upper elliptic property of a split matched array preserves the upper support
condition when the elliptic place is varied. Norm support at all other places
is preserved by equality of the local pairs, and all determinants at the
replaced place are norms.

The arrangement of the finite factors comes from Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter I, §6.3, printed pp. 54–57. The book invokes the setup of Lemmas 2.4
and 2.5 in Chapter I, §2, which uses coefficients of the same supercuspidal
representation in every upper factor at the cusp-form place and projective
regularity at the elliptic place. The finite comparison used here imposes
vanishing constant terms for the lower test and one upper factor at the
cusp-form place, regular elliptic support for the lower test, and twisted
regular elliptic support for the grouped upper test at the elliptic place.
