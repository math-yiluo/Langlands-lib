# Localized products at the critical place

`FamilyPlaceProductsStatement` applies the supplementary comparison at
the place selected by the component group argument. The character sums
are those of Arthur, *The endoscopic classification of representations*,
§3.5, pp. 160–164, and Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, v5, §4.3, pp. 98–100. This is a deduction
from the product and critical-place statements, with the local character
models and the covering by localizations as hypotheses.

## One set of local data

Fix the compatible family, its distinguished member, the component
forms and the critical place. `FamilyPlace.Covered` asks that each index
of the spectral expansion be active in some product localization with
the specified local rows and the trace identification at the place.
It uses `CriticalPlace.atMember` at the constant family of trivial
characters. The constant family is just a way to specify the tests and
traces. It need not give the relative character expansions. The finite
standard models refer to this same local basis.

Under the member identification and boundedness, the conclusion gives
isolation for every family of relative characters satisfying the packet
expansions, and a test selecting any specified member of a finite list of
basis traces. With the component identities, genericity, packet, rotation
and kernel conditions of `FamilyPlaceStatement`, surjective projection and
presentation of the pieces, one obtains a family of characters satisfying
those expansions and `FamilyPlace.Ready`. If the left hand side agrees on
all compatible families with a scalar times the signed sum at the critical
element, every coefficient of the presentation vanishes.

## Ordinary and doubled expansions

For `FamilyTraces.expansion` use `FamilyTraces.families` with its ordinary
spectral side. For `FamilyCompanion.expansion` use the spectral side with
`FamilyCompanion.extra`, keeping the same distinguished projection. The
member identification is definitional in both cases. The added index set
in the second case records the summands of the negative space separately.
`FamilyPlace.ModelIndependence` says that for a fixed decomposition,
isolation obtained with one model of these summands works with any other
model of the same compressed traces. The companion coordinate need not be
the distinguished coordinate. The statement does not require a choice
between the two unitary embeddings.
