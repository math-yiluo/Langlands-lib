# A rank-one count from boundary modes

`HasRankOneModeSpectrum` assumes an orthonormal family of discrete eigenrows at a fixed compact open level. Its closed span contains the fixed residual space. Each row has a locally bounded invariant representative, with a normalized minimal constant term on a common positive ray. Write \(s_i\) for the spectral value of row \(i\). Its expansion has finite support in a set \(p_i\) of real thresholds. With coefficients \(b_i(q)\) and positive rates \(r_i(q)\) one has
\[
 b_i(q)\ne 0 \quad\Longrightarrow\quad s_i+r_i(q)^2=q.
\]
Outside \(p_i\) the coefficient vanishes and the rate may be any positive number. Coefficients at distinct thresholds are orthogonal across rows. The quantitative hypothesis is that all coefficients of rows with \(|s_i|\le R\) lie in a common boundary subspace of dimension at most \(C R^m\) for \(R\ge1\).

## Counting argument

`HasRankOneModeSpectrum.eigenrowBound` combines the projection ray of `ArthurProjectionRay` with the integral identity of `RankOneBoundaryModes` and the comparison of `ThresholdTruncationCount`. Raise the base of the ray until the projection and pairing identities both apply, fixing it independently of \(R\). For a finite selection of low rows take the union of their supports. `HasRankOneBoundaryModes.extend` proves that summing over this union gives the same vector in boundary \(L^2\), since all added terms vanish. The shift of the base and the common measure normalization rescale each coefficient. They preserve both orthogonality at distinct thresholds and membership in the given boundary subspace. The range of the map sending row coefficients to linear combinations of the boundary sums therefore has dimension at most \(C R^m\).

The projection commutes with the level action when the finite level lies inside the maximal compact. Shifted orthogonality along the ray supplies the flow estimate required in `HasThresholdTruncation`. The polynomial residual count follows from `HasTraceClassCompressions.eigenrowBound_of_thresholds`.

`canonicalTraceClass_of_rankOneModeSpectrum` uses cofinality of those levels and the residual count criterion of `ResidualTraceClass` to conclude discrete trace class in relative rank one. The boundary expansions and their polynomial span estimate are inputs to this implication.
