# Tangent spaces by torus weight

`MatrixRootLine.weight` collects tangent matrices satisfying the character equation used by `IsRoot`. The latter means that the character is nonzero and its space is nonzero.

The comparison uses `MatrixSchemeStatement` and `MatrixRootSchemeStatement` as hypotheses. The injective tangent map supplied by the second statement takes each scheme weight space onto the corresponding matrix space by its character equation and its prescribed range. Thus `isInternal_weightSpace_of_isSplitTorus` transports to independence and spanning for the matrix spaces, including weight zero. For a maximal chart, `rootDatumExistence` gives stability under negation and `splitRootLieLine` gives dimension one for each root. The linear equivalence of a subspace with its image under an injection preserves this dimension.
