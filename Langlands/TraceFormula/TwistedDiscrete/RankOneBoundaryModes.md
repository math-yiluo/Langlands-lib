# Rank-one constant terms with several decay rates

`HasRankOneBoundaryModes` describes the minimal constant term of a function on the adelic group, pulled back to the boundary at height
\(x=\omega_\alpha(T_0)+\omega_\alpha(v)t\). For each \(t>0\), its product with the square root of the modular density at \(x\) agrees almost everywhere with
\[
  \sum_j e^{-d_jt} b_j,\qquad d_j>0.
\]
The sum lives in the boundary \(L^2\) space. Equality uses a representative of the entire sum. The exceptional set may depend on \(t\). Moving the base by \(av\) for \(a\ge0\) replaces \(b_j\) by \(e^{-d_ja}b_j\), as proved in `HasRankOneBoundaryModes.shift` by a finite sum identity.

## Tail pairings

`exists_thresholdExpansion_of_boundaryModes` derives the hypotheses of `HasThresholdExpansion` for the canonical tails along a sufficiently high Arthur projection ray. It uses locally bounded invariant representatives of the rows on the norm-one quotient. Assume the modes of row \(i\) have coefficients \(b_{ji}\) and rates \(d_{ji}\). Different indices \(j\) give orthogonal boundary subspaces across all rows. On the support of the coefficients the parameters satisfy \(s_i+d_{ji}^2=q_j\).

For cutoffs \(a,c\ge0\) the projection identity reduces the pairing to the common cutoff \(\max(a,c)\). The disjointness result in `RankOneCutoff` and the split integral of `RankOneSplitIntegral` then give an integral on a half-line. The change of variable to \(t\) in `affine_tail_integral` of [RankOneBoundaryValues](RankOneBoundaryValues.md) contributes the positive slope \(\omega_\alpha(v)\). The square root of its product with the measure constant is a common factor \(k\) for every coefficient. Pairing the two normalized sums in boundary \(L^2\) eliminates all off-diagonal terms. Each remaining exponential is integrable because its rate is positive. Thus the pairing of the tails of rows \(i,l\) is
\[
 \sum_j\int_{\max(a,c)}^\infty
 e^{-(d_{ji}+d_{jl})t}\langle k b_{ji}, k b_{jl}\rangle\,dt .
\]
This is a finite-sum extension of the calculation in `RankOneBoundaryValues`. It assumes the constant term expansions and their orthogonality.
