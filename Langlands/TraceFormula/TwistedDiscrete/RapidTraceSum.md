# Inverse Fourier transformation of the sum over labels

Given `RapidTraces` for a family $t_j$ of complex functions, `RapidTraces.total` is its pointwise sum. The decay estimate of order zero proves absolute convergence at every frequency. Moreover the support of the function $j\mapsto t_j$ is contained in the support of the summable family of constants at this order. Thus only countably many labels can contribute anywhere.

`total_majorant` proves that the absolute value of the total frequency trace is a rapid majorant. Measurability follows by restricting to the countable set of contributing labels. For the estimate of order $n$, sum the constants at that order.

`fourierInv_total` proves that inverse Fourier transformation commutes with summing the labels. In both sums discard the identically zero terms, then apply the integral theorem for countable series. Multiplication by the Fourier phase preserves the absolute integrals, so the summability required by that theorem is `RapidTraces.absolute`.

`contDiff_sum` proves smoothness of the sum of the inverse transforms. The absolute value of the total trace has integrable moments of every order, so the Euclidean Fourier differentiability theorem applies after reflection. This proof also allows an uncountable initial label set.
