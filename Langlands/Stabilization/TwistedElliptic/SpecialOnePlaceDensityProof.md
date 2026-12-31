# One-place densities in rational coordinates

`specialOnePlaceDensity` proves `SpecialOnePlaceDensityStatement` from
`SpecialMeasureReduction`. It applies `specialOnePlaceDensity_of_slices`
with two inputs.

* For two resolutions of the identity of the same connected reductive group,
  `TorusResolution.ambientClass_card_of_iso` applied to the identity isomorphism
  gives equal orders for the ambient classes. This makes the normalization
  on the common model independent of which resolution occurs in a transport.
* `AdelicPair.exists_sliceComparison` supplies one family of Haar measures
  comparing all ordinary stabilizer slices in every closed matrix embedding.

The reduction in `SpecialOnePlaceComparison` matches the model with this
family at the rational base point and carries the match to both lifts.
It identifies their outside measures for the given common outside subgroup.
The resulting comparison uses the supplied compact identity neighbourhood
and the ratio of the second tube mass to the first. The only special
transports needed are the two in the hypotheses.
