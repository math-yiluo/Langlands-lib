# Coherent cohomology of a dualizing complex

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.CoherentCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine open U of a locally Noetherian scheme X, `isFiniteTildeOn_homology_of_hasDualizingModelOn` identifies the restriction of H^i(K) with the associated sheaf of a finite Γ(U, 𝒪_X)-module, provided K has a dualizing model on U. The module is the i-th cohomology of that ring-level model: restriction and the affine sheafification functor are exact, and the model has finite cohomology.

Consequently, when K is a dualizing complex on X, its cohomology sheaves are coherent in every degree (`isCoherent_homology_of_isDualizingComplex`). The proof uses the finite-module description on the covering by affine opens and the coherence criterion of Tag 01XZ for a locally Noetherian scheme. Both results hold at any model of D(𝒪_X). The module docstring's variant for a second coherence predicate is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/CoherentCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.stacksIsCoherent_homology_of_isDualizingComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
