# Reconstructing a complex from its truncation tower

Module `StacksFrontier.AlgebraicGeometry.TotalDirectImage.TruncationTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme and E an object of D(𝒪_X) whose cohomology sheaves are all quasi-coherent.

- `AlgebraicGeometry.isIso_of_isDerivedLimit_truncGETower` (Tag 08D3): if L is a derived limit of the tower n ↦ τ_{≥ −n}E, presented by a map to the product of the tower and its distinguished triangle, and a map c : E → L composes with the product projections to the canonical truncation maps, then c is an isomorphism.
- `AlgebraicGeometry.exists_isDerivedLimit_truncGETower_of_isQuasicoherent`: the tower has a countable product and E itself is a derived limit of it.

The proof uses affine opens as a basis of test objects (`TopologicalSpace.Opens.hasEnoughObjects_of_isBasis`: a basis of opens covers every open). Quasi-coherent modules have vanishing higher derived sections on each affine open, read as modules over the sections of the structure sheaf (`isZero_rightDerived_evaluation_of_isAffineOpen`), so every cohomology sheaf of E is acyclic there (`isZero_rightDerived_evaluation_homologyFunctor_of_isAffineOpen`); this is the acyclicity condition of the general comparison of a complex with its truncation tower.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D3](https://stacks.math.columbia.edu/tag/08D3) | `isIso_of_isDerivedLimit_truncGETower` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TotalDirectImage/TruncationTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
