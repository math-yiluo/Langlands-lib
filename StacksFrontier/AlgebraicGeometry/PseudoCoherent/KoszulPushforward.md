# Polynomial pseudo-coherence and a conditional independence of affine embedding

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.KoszulPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isPseudoCoherentFrom_of_isBoundedFiniteFree_iso`: an object of D(R) represented by a bounded complex of finite free modules is m-pseudo-coherent for every m, the representing isomorphism serving as the approximation. In particular, by `isPseudoCoherentFrom_single_of_finiteFree`, so is a finite free module placed in degree zero.

For a commutative ring R, `isModuleRelativelyPseudoCoherentFrom_mvPolynomial_self` proves that R[y_1, …, y_n] is m-pseudo-coherent relative to R as a module over itself, for every m; `isModuleRelativelyPseudoCoherent_mvPolynomial_self` collects all m. The proof uses independence of the polynomial presentation (Stacks 065H) to reduce to the identity presentation, where the module is free of rank one. Unfolded at one presentation, `isModulePseudoCoherentFrom_mvPolynomial_of_surjective` says that for any surjective R-algebra map α : R[x_1, …, x_N] → R[y_1, …, y_n], the target is an m-pseudo-coherent module over the source through α.

For X and S affine and f : X → S locally of finite type, `isPseudoCoherentFrom_some_iff_forall_of_transport_fin` (Stacks 09VC under a hypothesis) shows that pseudo-coherent pushforward of E along some closed immersion of X into a finite-dimensional affine space over S factoring f is equivalent to the same along every such immersion. It assumes that m-pseudo-coherence transports along closed immersions between such affine spaces over S (the content of Stacks 09VA). Two immersions are dominated by closed immersions into a common affine space, which identifies the pushforwards. The transport hypothesis is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/KoszulPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
