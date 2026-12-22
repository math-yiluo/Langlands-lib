# Density of smooth elliptic eigenrows on the discrete part

The proof of Müller–Wakatsuki, Theorem 11.1, uses the discrete representation and compact type decompositions for the scalar action of a shifted sum of squares. Here `AdaptedFrame.discretePart_le` gives the corresponding density assertion for coefficient rows directly. For a connected reductive group over a number field, a compact subgroup $K$ of the infinite factor, an adapted family $(X,J)$ and a norm-preserving representation $\rho$ of the adelic group on a complex Hilbert space with continuous infinite orbits, it proves

$$
H_{\rm disc} \subseteq \overline{\sum_{s\in\mathbb C} \mathrm{smoothEigenblock}(X,\rho,s)}.
$$

The closure is in the ambient Hilbert norm. There is no restriction to a fixed finite level and no hypothesis of admissibility or a bound on multiplicities.

1. `dense_compactSmoothSet` first uses smooth approximation for the infinite group. For the next approximation a closed linear embedding of the algebraic group gives a faithful continuous finite-dimensional complex representation on the image of $K$ in the adelic group. Pull it back along the infinite inclusion. `dense_finiteSmoothVectors` then gives approximation by smooth vectors with finite-dimensional compact orbit span in the topology of all word derivatives. Evaluation at the empty word is continuous and returns the vector itself, giving approximation in norm.
2. On an irreducible summand, `AdaptedFrame.compactSmooth_mem` takes the span of the compact orbit of such a vector. Smoothness survives translation and finite linear combination. `AdaptedFrame.stable` gives invariance under the shifted sum of squares. By `le_smoothEigenblocks`, the image of this whole span under the isometric embedding belongs to the algebraic span of the ambient coefficient eigenrows.
3. `AdaptedFrame.discretePart_le` restricts the bounded operators to each irreducible closed invariant subspace. The continuous inclusion preserves the approximation of the first step. The closed span criterion for the discrete part finishes the proof.

The theorem concerns the full adapted family. Conditions on norm-one directions and polynomial counting estimates are separate from this density assertion.
