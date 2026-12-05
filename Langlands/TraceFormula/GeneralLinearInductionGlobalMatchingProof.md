# Global matching for cyclic automorphic induction

`generalLinearInductionGlobalMatching` proves
`GeneralLinearInductionGlobalMatchingStatement` at universe `u`. For a
cyclic extension \(L/K\) with degree \(l\), the comparison concerns local
transfer from \(\mathrm{GL}_m(L)\) to \(\mathrm{GL}_{ml}(K)\) in adelic
matrix coordinates and the resulting rational orbital terms.

## Matching the rational terms

The proof first fixes the Haar normalizations from the finite set of
places \(S\) and the given local measures. It takes the positive constant
to be `NH.scalar / (inductionWeilHaarScalar K L m * NG.scalar)`. The two
Haar factor records compare the ambient Haar measures to their local
coordinate measures, and `inductionWeilHaarScalar` converts between
the ambient Haar measure for the Weil restriction and the pushforward of
Haar from \(L\). The constant is fixed before the choice of test functions
or orbital terms.

For a directly matched regular semisimple pair, the proof transports the
norm-one centralizer measure across `inductionNormOneCentralizerEquiv`,
which identifies the rational subgroups and preserves the rational
covolume for the transported measure. The determinant twist is trivial
on the induced centralizer by the norm-kernel condition. The measured
local comparisons, including the unit comparisons outside \(S\), give
full adelic matching for positive scalar translates. The transfer-factor
product is one, and its values at the infinite places are invariant under
the translating squares. Fubini and the positive scalar change of
variables give matching for the averaged functions. Rational conjugacy
and invariance of the orbital term under compatible measure choices give
the comparison for the specified representatives and measures.

When the restricted class is nonregular, localization and rational
conjugacy preserve that condition. The specified finite-place supports
force the source and target integrands to vanish on the relevant orbits,
including after positive scalar translation.

## Elliptic classes outside the image

Ellipticity at the specified finite place implies rational ellipticity.
By `exists_restrictionEmbedding_intertwiner`, triviality of the twist on
the norm-one centralizer then forces the rational conjugacy class to meet
the image of restriction of scalars. This contradicts the hypothesis
that the class is outside the rational image and gives the second
conclusion.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Mathematical Journal 78 (1995), 131–192,
§§7.3–7.8, registered as `henniart-herb-1995-induction`. The proof uses
their orbital product comparison and transfer-factor identities through
the hypotheses of the stated proposition. The field-containment step of
§7.3 is formalized through a Chebotarev argument, and the conjugacy step
uses the common characteristic polynomial in two bases.
