# From the centre calculation and inner comparisons to functoriality

`SpecialPairsFunctorialityStatement` states three implications for the
first three inputs of `SpecialPairsReductionStatement`. All propositions
in a given implication are taken in the same universe.

* `SpecialCentreStatement` implies `SpecialIdentifiesStatement`.
  The centre calculation enters when two special pairs at the
  intermediate point have different cochains. The pointwise ratio
  belongs to the stable subgroup by `LPair.cochain_ratio_mem_I_of_special`
  in `SpecialPrenormReduction`, the calculation behind Labesse III.4.4.
* `InnerCanonicalStatement` implies `SpecialCanonicalStatement`.
  The general comparison of resolutions in `InnerComparison` applies
  because a special identification has inner Galois discrepancy on
  both the ambient group and the stable subgroup.
* `SpecialIdentifiesStatement` and `SpecialCanonicalStatement` together
  imply `SpecialComposeStatement`. Once there is a canonical comparison
  for the product identification, agreement on one induced transport
  suffices. The mathematical issue is how the corrections compose,
  including the mixed term in `CoeffComplex.Transport.comp`.

These are internal implications for the comparison used in Labesse
IV.2.1 and IV.3.3. The ellipticity and compatibility inputs of
`SpecialPairsReductionStatement` are separate.
