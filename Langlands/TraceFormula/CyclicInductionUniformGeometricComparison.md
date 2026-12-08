# Uniform cyclic induction comparison of geometric expansions

`CyclicInductionMatchingAtLevel` gives two factorizations of a pair of adelic tests. At each retained place the tests satisfy weighted transfer matching. Outside the level the factors are indicators of the integral subgroups. The predicate also requires one retained finite place where the lower test is supported on the regular semisimple set and the upper test has regular semisimple support after restriction of scalars.

`CyclicInductionGeometricValues` records an ordinary geometric expansion over \(L\) and a weighted one over \(K\), both for the tests averaged over their positive real factors. Each expansion can use its own finite elliptic place in the rational class index.

`CyclicInductionUniformGeometricComparisonStatement` gives a positive real \(c\) such that these expansion values satisfy \(t_H=[L:K]\,c\,t_G\) at every level containing the initial one. Its hypotheses include the cyclic extension and norm-kernel character, the product formula for the transfer factor, its compatibility with the infinite positive real action, and normalized Haar measures and matching units outside the initial level.

The fixed-level comparison comes from the pairing of the geometric terms in Henniart–Herb, *Automorphic Induction for \(\mathrm{GL}(n)\) (over Local Nonarchimedean Fields)*, §§7.4 and 7.7. `generalLinearInductionGlobalMatching` gives the term relation and vanishing off the restriction image. `inductionAverage_zero_on_nonregular_orbit` gives the vanishing on upper orbits with nonregular restriction. `generalLinearInductionFromGeometricExpansions` sums the paired terms, with the degree coming from the rational class count in the restriction fibres.

`CyclicInductionMatchingAtLevel.of_subset` pads the local lists by integral unit functions and uses the adelic factorization under level enlargement. It preserves the same whole tests, so their two expansion values remain valid. `exists_uniform_pos_scalar_of_levels` then makes the comparison scalar uniform over the directed system of levels.
