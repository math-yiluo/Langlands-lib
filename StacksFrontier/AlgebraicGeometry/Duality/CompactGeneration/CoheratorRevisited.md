# The triangulated subcategory of complexes with quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.CoheratorRevisited`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `derivedQuasiCoherent_isTriangulated` says that the full subcategory D_QCoh(𝒪_X) of D(𝒪_X) consisting of the objects with quasi-coherent cohomology is a triangulated subcategory, for any scheme X and any model of D(𝒪_X). Quasi-coherent module sheaves form a weak Serre class: they are closed under isomorphisms, kernels and cokernels between members, and extensions. The general derived-category construction for a weak Serre class gives the claimed triangulated subcategory. The module docstring announces [Stacks, Tag 0CR0], a right adjoint to the inclusion D_QCoh(𝒪_X) → D(𝒪_X) under a compact-generation hypothesis, and an isomorphism-closure instance; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/CoheratorRevisited.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Duality.Coherator.derivedQuasiCoherent_isClosedUnderIsomorphisms`, `Stacks.Duality.Coherator.exists_isTriangulated_rightAdjoint_derivedQuasiCoherentι`, `Stacks.Duality.Coherator.isLeftAdjoint_derivedQuasiCoherentι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
