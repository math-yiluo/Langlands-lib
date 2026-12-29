# Compatibility with inner abelianization

The theorem `specialCompatibilityReduction` proves `SpecialCompatibilityReductionStatement`. Its first implication uses `InnerLawsStatement` at the target special point. Given a comparison satisfying `SpecialData.Transports`, its canonicality supplies an alignment, a correction and an induced cochain transport. The resulting map on relative classes is the prescribed comparison. The conjugating point from `Alignment.exists_conjugator` allows `Alignment.Induces.inner_ab` to identify the images of both inner abelianizations of the same adelic point under this map.

For the second implication the two conditions of `SpecialData.Compatible` are precisely the ambient equality and equality for related cosets. Apply `SpecialAmbientStatement` and `SpecialRelatedStatement` to the same comparison and pair their conclusions. Compatibility for related cosets is an input to this implication.
