# Height concentration for the ordinary and twisted discrete spectra

Fix an adelic group of a connected reductive group over a number field, a smooth model, and a finite family $X$ of tangent vectors at infinity. Write $P$ for the differential of the canonical projection to norm one. All coefficients live on the same canonical automorphic quotient, with its canonical measure.

`CanonicalHalfMass hG hs X` concerns only the ordinary right action. It asks for a positive-dimensional closed matrix embedding such that, at each compact open finite level, there are constants $L\ge 0$ and $c\in\mathbb N$ with the following property. For $R\ge 1$ and $|s|\le R$, every unit vector in the discrete eigenblock for $PX$ at $s$ has integral of its squared absolute value at least $1/2$ on the image of the adelic height sublevel $L R^c$. The embedding is common to all levels. The constants may vary with the level. For a compact quotient, `canonicalHalfMass_of_compact` uses a closed linear realization of positive size and the height exhaustion to take $c=0$.

## Transfer

For a representation agreeing with the ordinary action on the norm-one group, composing its weak coefficients with `normOneInf` gives the ordinary coefficients. Smoothness therefore passes to the ordinary coefficients. In each norm-one direction the whole one-parameter group lies in the locus of agreement. `orbitD_twice_eq_of_normOne` evaluates the iterated invariant derivative at the identity as the second derivative at zero on this curve. The value and all the second derivatives in the sum of squares agree, so `AgreesOnNormOne.smoothEigenrow` preserves the scalar $s$.

For `Datum.action`, `isIrreducibleSubrepresentation_characterTwist_iff` identifies the irreducible subspaces, hence their closed span. The compact finite level acts through the norm-one group. This proves `Datum.discreteEigenblock_le`, inclusion of the twisted eigenblock in the ordinary one, and `Datum.halfMassAtHeight` transfers the ordinary estimate with the same witnesses.

## Counted spectra

Given an adapted frame and compactness of its designated subgroup at infinity, `AdaptedFrame.canonicalSpectrum` and `Datum.countedSpectrum` apply `AdaptedFrame.countedSpectrumOfHeight`. The spanning condition gives the smoothing kernels by `hasFrameKernels_of_span`. Both spectra use precisely the family $PX$, as recorded by `canonicalSpectrum_X` and `countedSpectrum_X`.

This is a derived criterion for the spectral counting input to the elliptic estimates in Müller–Wakatsuki, Theorem 11.1, printed pp. 14–16, especially (11.1) and the treatment of (11.2). The criterion uses the localized Bessel bound of `PolynomialCount`. For a general noncompact quotient the ordinary half-mass estimate remains a hypothesis.
