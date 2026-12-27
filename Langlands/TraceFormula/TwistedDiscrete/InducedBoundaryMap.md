# Boundary restriction as a continuous linear map

Let the norm-one rational quotient of the inducing Levi be compact. `exists_boundaryRestriction` gives a continuous complex linear map from the induced Hilbert space to the boundary \(L^2\) space of `InducedBoundaryPairing`. The boundary measure is the product of Haar measure on a fundamental domain of the norm-one Levi group and Haar probability on the compact subgroup. `IsBoundaryRestriction` requires that for every continuous normalized section \(\varphi\) representing \(x\), the image of \(x\) agrees almost everywhere with \((m,k)\mapsto\varphi(mk)\), using the Levi embedding.

## Proof

`memLp_boundaryRestriction` descends the restricted continuous function in the Levi variable by left rational invariance. Compactness of the product of the quotient and the compact subgroup gives a uniform bound on its norm. Pulling the bound back gives square integrability on the original slice since the fundamental domain has finite measure. This argument also works with a noncompact fundamental domain.

`exists_boundaryPairing` gives a single constant \(C>0\) with \(\langle x,z\rangle=C\langle b,c\rangle\) for the corresponding restricted classes. Form the set of pairs \((x,\sqrt C\,b)\) arising from sections. Its two projections have equal Gram pairings. The graph extension theorem `exists_continuousLinearMap_of_inner_eq` yields a continuous linear map agreeing with the second projection on these pairs. Dividing by \(\sqrt C\) recovers the prescribed normalization. The conclusion asserts existence and agreement on sections.
