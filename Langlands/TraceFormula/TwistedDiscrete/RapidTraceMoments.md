# Rapid decay with summable constants over labels

For measurable traces $t_j$ on a Euclidean frequency space, `RapidTraces` requires at each order $n$ a summable family of nonnegative constants $c_j$ such that

$$
\lvert t_j(p)\rvert\le c_j(1+\|p\|)^{-n}
$$

at every frequency. The measurability used here is almost everywhere strong measurability. `SpectralRows.Bound.rapidTraces` derives the estimate for operator traces from a spectral row estimate with a rapid majorant. The constant at a label is the total row weight of that label times the corresponding decay constant of the majorant. The bound on the absolute trace follows by comparison with the trace norm in a Hilbert basis.

`RapidTraces.weighted` proves stability under adding a finite weighted family. It adds the individual decay constants with the absolute values of the coefficients. `majorant` gives a `RapidMajorant` for the norm of each trace. `rapidDecay` also gives the value decay hypothesis used in `GlobalWeightedCharacter`.

For a moment of order $k$, `summable_moments` uses the estimate at order $k+\dim A+1$ and integrates the remaining inverse power. This proves summability of the absolute moment integrals across labels. `absolute` gives the unweighted case. Finally `contDiff_fourierInv` applies the Euclidean Fourier differentiability theorem to all the moments for a single label, with reflection to give the inverse transform.

These results follow from the spectral row trace bound and Euclidean Fourier analysis.
