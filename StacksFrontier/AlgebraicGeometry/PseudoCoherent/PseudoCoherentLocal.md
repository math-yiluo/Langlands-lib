# Locality of degree-m pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a cochain complex of module sheaves is m-pseudo-coherent after restriction to a neighbourhood of each point, `isPseudoCoherentComplexFrom_of_local` shows it is m-pseudo-coherent on the ringed space. The step is `exists_local_strictlyPerfect_approximation_of_restrict`: a strictly perfect approximation of 𝒦|_U over an open V of the subspace U is carried by the comparison functor of `CorrespondingOpens` to the corresponding open W of X, where `CorrespondingOpens.restrictComplexCompareIso` identifies the carried target with 𝒦|_W; isomorphisms on cohomology above m and the epimorphism in degree m are kept. The general lemmas `CategoryTheory.isIso_homologyMap_of_iso` and `CategoryTheory.epi_homologyMap_of_iso` say that an isomorphism of complexes is an isomorphism, hence an epimorphism, on cohomology in each degree.

The derived-category theorem `isPseudoCoherentFrom_of_local_restrict` chooses a representative complex `𝒦` of `E`; since `𝒦|_U` represents the derived restriction of `E` to `U`, Stacks 08CC part (2) (`isPseudoCoherentComplexFrom_of_iso`) makes `𝒦|_U` an m-pseudo-coherent complex, and `isPseudoCoherentComplexFrom_of_local` concludes. It assumes derived categories of `𝒪_X`-modules and of the modules on every open subspace.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
