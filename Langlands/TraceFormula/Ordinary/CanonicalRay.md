# Integrability from forward intertwining blocks

In the splitting after (3.14) of Arthur, *A stable trace formula I. General
expansions*, §3, pp. 47–49, each intermediate Levi contributes a product
of the outside scalar coefficient and a local weighted trace. This module
derives a sufficient condition for absolute integrability of each such
term on the full relative axis, for the given level test and spherical
label. It uses the canonical density normalization of Arthur, *Canonical
normalization of weighted characters and a transfer conjecture*, §2,
pp. 4–6, preceding (2.4).

For an interval $M\le K\le N$, `LocalNormalization.CanonicalRay`
specifies a height model, a transverse ray for $K$, and a finite block
realization of each smooth input vector for each chamber. The forward
scalar and relative density are the products of `LocalNormalization` at
the actual relative twist, evaluated along the extended ray. The action
required in `CanonicalBlock` uses the given normalized operator transported
back by the height isometry. The block hypotheses include control of the
normalized matrices and injectivity of the forward operator at retained
centers.

`normalized` applies `PhaseFactors.normalize` to this path. Its continuity
and zero initial value follow from linearity of extension. The phases on
the common regular domain yield the scalar ray factors, and
`NormalizedRay.ofBlocks` supplies the matrix comparison. Given these data
for all Levi intervals and spherical labels, `testBlocks` uses the Levi
interval bijections, compact models and finite profiles at the radius to
compress the tested weights.

`integrable` uses the Casimir action for the selected label and the height
pairing to apply `TestBlocks.integrable`. This first gives integrability
for the family restricted to the conull domain. On this set the original
and restricted operators agree, hence their induced weights and resulting
traces agree. Almost-everywhere congruence therefore gives integrability
of `OutsideData.fullTerm` with the original family. The theorem assumes
the stated representation data and concerns a single label and interval.
