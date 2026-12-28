# Measurable multiplicities in general position

James Arthur, *A stable trace formula I. General expansions*, §3, pp. 45–46, introduces the measure (3.11), the induction multiplicities in (3.12) and the description in general position. This module derives a measurability result for the transpose formed in general position. It separates the measurable branch used for integration from the potentially more complicated multiset of constituents on exceptional parameters.

For affine parameter data `A`, `A.RegularDomain U` requires general position and agreement of the branch with a measurable function throughout each retained set in `U`. The theorem `exists_regularDomain` uses a measurable representative of the almost everywhere measurable branch. On each axis it removes a measurable null set covering the failure of either general position or agreement. The choice works simultaneously for all tests and all target Levis. The spectral measure of `U.families` is the original spectral measure by `Conull.spectralMeasure`.

Suppose equality of target representation classes is measurable. For a fixed source and discrete inducing class the retained multiplicity is
$$
  1_U(\xi)\,1_{\{\pi=b(\xi)\}},
$$
where $b$ is the measurable representative on the axis. The two indicators give joint measurability (`RegularDomain.multiplicity`). There is no measurability requirement on the unrestricted multiplicities at omitted points. The same affine charts cover the retained occurrences. With finite-dimensional Borel parameter space, inversion of these charts supplies `RegularDomain.lists` and hence measurability of the coefficient.

For radial charts and normalized axes, `RegularDomain.ae_coefficient` proves independence almost everywhere for the spectral measure. On each branch the equality follows from `ae_coefficient_branch` by measure preservation of the matching isometries. Measurability of the two restricted coefficients permits passage to the pushforward measures and their weighted sum. This comparison concerns two regular domains. It gives no identification with the unrestricted pointwise transpose on exceptional strata.
