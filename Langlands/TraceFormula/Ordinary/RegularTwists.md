# Regularity for almost every relative twist

The outside factors in the comparison of operator families in Arthur,
*A Stable Trace Formula I*, §3, p. 48, are evaluated along a unitary
twist. This module derives the almost-everywhere scalar limit needed for
integration, using the partial $L$-functions defining `Satake.r`.

For one `PartialL` the complement of its domain is discrete since every
punctured neighborhood can be shrunk to avoid the complement.
Second countability of the real line gives countability and hence
Lebesgue measure zero. This proves `PartialL.ae_domain`.

For a given Levi space $L$, each active root coordinate on
$a\cap L^\perp$ is a surjective real linear form. In fact its restriction
to the line through the projected root has nonzero slope. The Haar
measure lemma `ae_comp_linearMap_mem_iff` pulls the full-measure domain
back along that form. Intersecting the conditions for finitely many roots
gives `ChamberSplitting.ae_regularSet` for any additive Haar measure on
the relative space. Inactive coordinates impose no condition.

`SectionFamily.outsideChambers` uses the same choice of partial
$L$-functions as the continued coefficient, for a spherical label and a
relative twist. Since the parameter map sends the twist measure to an
additive Haar measure, `ae_representative` applies
`ChamberSplitting.partial_representative` almost everywhere. Thus at
almost every twist the half-shift family admits one smooth representative
with the prescribed `projectedRatio` limits for all intermediate Levis.
The representative is chosen pointwise. No measurability of a choice of
representatives is asserted.
