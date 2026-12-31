# The relative chamber in coroot coordinates

Fix a standard parabolic with relative simple roots \(B\). In the real coroot coordinate space \(\mathbb R^B\) write \(R\) for `relativeSplitRootCoordinates`, which evaluates the omitted simple roots on the relative split vector. `relativeSplitChamber` with lower bound \(b\) is
\[
 \{x\in\mathbb R^B\mid b_j<(Rx)_j\ \text{for every }j\in B\}.
\]
The coordinates of \(b\) are simple root values.

`relativeRootEquiv` upgrades \(R\) to a linear equivalence. The comparison of sums of absolute coordinates in `AdelicRelativeSplitChamberIntegral` implies that its kernel is zero. Finite-dimensionality gives surjectivity. The chamber is open by continuity of the coordinate forms and contains the inverse image of \(b+\mathbf 1\). Every nonzero vector with nonnegative root coordinates is a forward direction. The rays `relativeChamberRay` are the inverse images of the standard coordinate vectors, and `relativeChamberRay.sum` reconstructs a vector from its root coordinates.

For the family attached to a maximal split torus and generic cocharacter, `relativeSplitCutoff_eq` identifies Arthur's \(\tau_S^G(H_0(z_S(x))-T)\) with the indicator of this chamber. `relativeChamberBase` takes the omitted root values of the level projection of \(T\). To compute the height of \(z_S(x)\), the proof uses a torus lift with prescribed logarithm. Its relative split vector is fixed by the level projection. Subtracting the projected parameter in `ArthurRelative.tau_eq` gives precisely the strict inequalities defining the chamber, with zero cutoff on its boundary.
