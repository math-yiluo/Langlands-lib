# Matching the stable torus part of a discrepancy

The comparison uses conjugation by $f$ on tests. Diagonal constants are matched by ordinary conjugation. Move the central factor $b_σ$ in the source discrepancy to the right using its commutation with the stable subgroup. Matching multiplication, inversion and Galois action then shows that the product of the stable cover and stable torus factors matches the target discrepancy divided on the right by the constant point of $f b_σ σ(f)^{-1}$.

`matched_stable` removes the matched stable cover factor on the left. The remaining point is in the enlarged stable torus by the stable part of `Matching`. Its image under the torus inclusion is locally constant by the explicit product formula. Injectivity of this inclusion gives local constancy of the torus point itself.
