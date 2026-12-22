# Density for the projected sum of squares

This is a derivation of the discrete spectral resolution used for the shifted sum of squares in the estimate of (11.2) of Müller–Wakatsuki, Theorem 11.1. The infinite group is that of a connected reductive group over a number field. Fix a compact subgroup $K$ and an adapted frame $(X,J)$ for it, and let $Y_i=dq_1 X_i$ for the canonical norm-one projection $q$. The ambient representation $\rho$ of the adelic group preserves norms on a complex Hilbert space and has continuous infinite orbits.

`AdaptedFrame.discretePart_le_normOne` gives the inclusion

$$
H_{\rm disc}\subseteq \overline{\sum_{s\in\mathbb C}\mathrm{smoothEigenblock}(Y,\rho,s)}.
$$

To see this, work first in a closed irreducible subrepresentation. For a compact-finite smooth vector, the finite-dimensional span of its $K$-orbit consists of smooth vectors and is $K$-stable. `AdaptedFrame.normOne_stable` makes this span invariant under the projected sum of squares. Diagonalization by `le_smoothEigenblocks` puts the image of the original vector in the algebraic sum of the ambient coefficient eigenblocks. This is `AdaptedFrame.compactSmooth_mem_normOne`. The dense approximation by `compactSmoothSet` and continuity of the inclusion give the result on each irreducible subrepresentation, hence on their closed span.

`AdaptedFrame.countedSpectrum` uses the vanishing of the rational character differentials on the $Y_i$, the inclusion above and `CountedDiscreteSpectrum.of_dense` to give the counted discrete resolution at every compact open finite level. It requires `EigenrowBound` at each such level, with constants and exponents allowed to vary with the level. The inclusion itself is independent of this polynomial counting hypothesis.
