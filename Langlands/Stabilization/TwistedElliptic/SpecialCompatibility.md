# Compatibility of comparison with the two class maps

The two conjuncts of `SpecialData.Compatible` give separate assertions
under the hypotheses of `SpecialCompatibleStatement`. In both assertions
`C` is a topological group isomorphism on relative classes transporting
one special datum to the other along a geometric point `y`.

* `SpecialAmbientStatement` asserts that for an adelic point of the original
  group, any two inner abelianization classes computed in the respective
  resolutions have images in relative classes that correspond under `C`.
* `SpecialRelatedStatement` asserts that for special cosets related by `y`
  in the sense of `Enlargement.Related`, their `classOf` values correspond
  under `C`.

`SpecialCompatibilityReductionStatement` asserts that the structural laws
`InnerLawsStatement` imply `SpecialAmbientStatement`, and that the two
assertions above imply `SpecialCompatibleStatement`. These are internal
steps in the comparison used for admissible pairs. The first implication
isolates the comparison on the original group, which can be formulated
without choosing a coset in either special space.
