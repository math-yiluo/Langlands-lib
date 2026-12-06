# Projective coordinates from a basis

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinates`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring k and a k-module V with a basis indexed by `Fin (n + 1)`, `projectiveSpaceOfModuleIsoProjMvPolynomial` identifies `P(V) = Proj (Sym_kV)` with `Proj k[T₀, …, T_n]`. The inverse graded homomorphisms carry the irrelevant ideals to one another, and the map on degree zero respects k. Thus `basisProjectiveSpaceOfModuleIso` identifies `P(V)` with `P_k^n` over `Spec k`.

For an invertible module L on a k-scheme X and `n + 1` sections generating its stalks, `toProjectiveSpaceOfModule` composes the map to `P_k^n` with the coordinate isomorphism in the direction `P_k^n → P(V)`. The composition with the inverse recovers the original map, so `isImmersion_toProjectiveSpaceOfModule_iff` transfers the immersion condition. This construction is made with a chosen basis; no pullback identification with `𝒪(1)` is asserted here. The change-of-basis automorphism, the version for a vector space of dimension `n + 1` and the independence of the immersion condition from the basis, which the module docstring lists, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCoordinates.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 11 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.basisChangeProjectiveSpaceIso`, `AlgebraicGeometry.basisChangeProjectiveSpaceIso_hom_comp_toSpec`, `AlgebraicGeometry.basisProjectiveSpaceIso_hom_comp_toSpec`, `AlgebraicGeometry.finrankProjectiveSpaceOfModuleIso`, `AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_congr_basis`, `AlgebraicGeometry.toProjectiveSpaceOfModule_comp_basisChangeProjectiveSpaceIso`, `AlgebraicGeometry.toProjectiveSpaceOfModule_comp_toSpec`, `AlgebraicGeometry.ι_toProjectiveSpaceOfModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
