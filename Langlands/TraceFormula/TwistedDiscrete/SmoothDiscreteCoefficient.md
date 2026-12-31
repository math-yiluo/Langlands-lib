# Smooth compactly supported normalized discrete coefficients

`discreteTrace` is the scalar trace of `piDisc`, with the main term and the weighted proper regular classes. For the compact adelic test $f$, `coefficient_eq_fourierInv` identifies its inverse Fourier transform with the normalized coefficient as a function of height. The real inner product is symmetric, so the external phase has exactly the argument in `coefficient`.

Assume distinct labels, compactness of the outside group, and eventual membership in the local levels. For an isometric action with almost everywhere strongly measurable orbits and trivial action on the lifted fixed heights, `CountedDiscreteSpectrum.rapidTraces` proves rapid decay of the selected traces with summable constants across labels. Choose a left level of the compact test. Counting gives the elliptic rows there. Their bound uses the partial Fourier mass of an iterated elliptic test times the norm of the bounded right factor. This is a rapid majorant by `Slice.rapidMajorant_frequencyMass`.

Suppose the positive split centre is preserved, the normalized proper actions kill the lifted fixed heights, and counted discrete spectra are given for both the normalized main and proper actions. With finite Levi and regular-class indices, `rapidTraces_of_countedSpectrum` applies the single-action result to the main twist and each proper twist. The finite weighted sum theorem retains summable decay constants at every order.

`smooth_discrete_coefficient` proves that each coefficient and the sum over all the chosen labels are smooth with compact support in height. Moreover the sum equals the inverse Fourier transform of the total frequency trace. Smoothness follows from the moments of the individual and total traces, and the support conclusions use normalized inversion on the height fibres. In particular the compact height image of the test support is common to all the coefficients.

This combines the trace estimates from elliptic rows with the Fourier moment theorem and the normalized coefficient support theorem.
