# Ordinary spectral stabilization and its coefficients

`ordinary` proves [`OrdinaryStatement`](Ordinary.md). It specializes the two sides of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.8.1(1), p. 1241, for the given spectrum and endoscopic family. For every coefficient function \(d\) the two distribution identities are equivalent. The comparison does not require either identity as a hypothesis or prove stabilization on its own.

## Character on the full space

For a test \(f\), write \(L\) for the integrated operator, \(R\) for its finite-dimensional range and \(C\) for the test-generated core. The inclusions \(R\subseteq C\subseteq V\) let `trace_ordinary` factor both operators through \(R\). On \(C\) the identity extension leaves the restriction of \(L\) unchanged. Reversing the factors on either space gives the same endomorphism of \(R\), namely \(L\) restricted to \(R\). Two applications of `FiniteRankEnd.trace_eq_of_factorization` therefore give the same trace.

## Coefficient of each endoscopic datum

The hypothesis `E.a = 1` concerns the prescribed cocycle. A [global representative](../../../Endoscopy/Data/Localization.md) can have a different cocycle that is locally cohomologous to it. `weight_ordinary` works for every representative cocycle admitting the given global data on an untwisted matrix group. This explains why the final proof can leave `E.a = 1` unused. It retains the reductive model and diagonal Cartan assumptions of the [coefficient comparison](../../Coefficient/ComparisonProof.md).

* `lattice_identity` uses the surjection onto the split lattice, the quotient of the coinvariants by torsion. The lattice is free, so exponentials of its integer coordinates separate points by `free_ext`. Pull each character back along the surjection and realize it by `C.G.eval`. Conjugation by the identity fixes the corresponding central element. The descent equation now gives the identity action on the lattice. `arthurDeterminant` then gives surjectivity of `kappaRestriction`.
* `centre_le` uses the [connected centralizer argument](../../../Endoscopy/Data/StandardOutKernelProof.md) independently of the cocycle. Replace the semisimple element by an elliptic one with the same centralizer and put it in a compact subgroup. Each ambient central element commutes with the connected centralizer, so the compact subgroup criterion puts it in that connected centralizer, the endoscopic dual. By `outKernel_eq` the outer kernel thus lies in the endoscopic dual. The relative indices giving the central defect \(q\) and, by `automorphismIndices`, the component order of the central quotient are both one.

Surjectivity and \(q=1\) give equality of the MW and Arthur coefficients by `mwArthurCoefficient`. By `fixedCoordinates`, elements of `fixedG` lie in the ambient centre. The identity component of `fixedG` thus lies in the endoscopic centre and equals `overlap`. It also equals `kappaG` because the matrix twist is trivial. With \(c_\kappa=|\pi_0(\kappa_G)|\), the same comparison gives
\[
 c_\kappa\,\iota_{\rm Arthur}=q\,\iota_{\rm KS}
 =c_\kappa\,\tau_1(G)\tau_1(G')^{-1}|\operatorname{Out}_G(G')|^{-1}.
\]
`fixedCoordinates` gives \(c_\kappa>0\), so cancellation yields the Kottwitz coefficient.

## Distributions and discrete model

After casting the coefficient equalities from \(\mathbb Q\) to \(\mathbb C\), `ordinary` replaces each endoscopic weight while retaining the same stable transfer. On the spectral side it replaces each character inside the sum over representations and then the sum over infinitesimal characters. `tsum_congr` preserves the order of summation throughout. Rewriting both distributions gives the equivalence for \(d\).

The identity automorphism induces the identity on adelic points. Together with the trivial character, the unit origin and the identity implementing isometry, this gives the first four conclusions of [`Conventions.trivialTwistSpectral`](../../Conventions/TrivialTwistSpectralProof.md). The central action, central character and determinant are trivial, and the main action is canonical right translation.
