# The normalized discrete coefficient on every height fibre

The virtual operator `fibreDisc` uses the same selected main space and proper regular classes as `piDisc`. It replaces each normalized frequency test by its integral on the height fibre, with the same twist operator on the input. `fibreDisc_zero` identifies the zero case with `sliceDisc`.

Let $T_s(p)$ be the virtual operator `piDisc` for the compact test $f$ and $Z_s(X)$ the corresponding `fibreDisc` for a matching disintegration. Assume that the automorphism preserves the positive split centre and that the proper actions kill the lifted fixed heights. Assume also the selected fibre estimates for the main action and all proper actions, and finiteness of the Levi and regular-class indices.

`coefficient_eq_fibre` proves `LabelTraceBound` and componentwise trace class of both families at every parameter for every label in the specified set. It also proves

$$
\operatorname{coefficient}_s(X)
=\int e^{2\pi i\langle X,p\rangle}\operatorname{tr}T_s(p)\,dp
=\operatorname{tr} Z_s(X).
$$

Here each virtual trace consists of the main trace plus the proper traces weighted by their Levi coefficients. The proof evaluates the uniform estimates at the given twists and uses `labelTraceBound_of_components` for the absolute sum over labels. `coefficient_eq_of_components` multiplies the individual trace functions by the norm-one phase, moves the finite weighted sum through the integral, and uses the individual inversion formulas. Each proper coefficient occurs once.

`coefficient_eq_fibre_of_countedSpectrum` obtains the selected estimates from counted discrete spectra of the normalized actions. It requires distinct labels, compactness of the outside group, and eventual membership of each adelic point in the local levels. In particular this application derives the trace-class conditions on all fibres from spectral counting.

The construction combines normalized fibre inversion with the finite virtual sum and the external phase in `NormalizedDiscrete`.
