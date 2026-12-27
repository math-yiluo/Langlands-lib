# Covolumes of stable centralizers from reductivity and restriction of characters

`stableCovolumeReduction` proves `StableCovolumeReductionStatement`. Its
premises are `StableIdentityReductiveStatement` and
`StableSplitComponentStatement`. The conclusion `StableCovolumeStatement`
gives a positive strip covolume at every Haar scale. The proof works for
all the quasi-semisimple rational twisted points in those propositions.

## Centrality in the stable centralizer

Write \(I\) for the stable centralizer, \(D\) for the identity component of
the full centralizer and \(Z\) for `centralPart`. The definition of \(I\)
uses the scheme image of multiplication from \(Z\times D\). The projection
onto this image is schematically dominant. The Hopf subalgebra faithful
flatness theorem applied via `AffineHomImageHopfAdapter.flat_and_surjective`
makes the projection flat and surjective, hence epimorphic over the base
(`Centralizer.projection_epi`).

Let \(a:A\to I^\circ\) be central, with \(A\) affine. To show that its
composite into \(I\) is central, `isCentral_of_commute_of_epi` reduces the
problem to commutation with the multiplication projection on test schemes.
After composing with the monomorphism \(I\to G\), the image of any point
of the source of that projection is the product of an ambient central point
and a point coming from \(D\), by `comp_projection_stableι` and
`centralPart_mem_center`. Under `exists_stableIdentityIso`, the latter
point comes from \(I^\circ\) with the same image in \(G\), so it commutes
with the image of \(a\) as well. This proves
`Centralizer.isCentral_stable_of_identityComponent`.

## Applying the volume argument

`stableCovolume_of_inputs` specializes the reductivity premise to the
number field and applies the preceding centrality result to each split
component of the neutral group. The second premise supplies finite
generation and the character restriction hypotheses for the stable group.
The conclusion now follows by `hasCovolumes_of_splitComponent` in
`StableStripChart`. That module obtains the logarithm section in the
positive centre and applies `StableNormOneVolume` and `CocompactCovolume`
to transfer finite volume from the connected group. The strip formula
then includes the factor given by the order of rational character torsion.
