# Separated morphisms descend to a stage

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Diagonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an essentially small cofiltered system with affine transitions and a chosen limit, `exists_isSeparated_baseChange_of_isLimit` proves that a morphism over a stage which becomes separated over the limit becomes separated at some later stage (Tag 01ZQ). The stage base, source and target are assumed quasi-compact and quasi-separated.

The proof compares the diagonal with its base change, so the separatedness hypothesis becomes the closed-immersion hypothesis on the diagonal over the limit. The stage diagonal is locally of finite type, and its schemes satisfy the needed quasi-compactness and quasi-separatedness conditions. Closed-immersion descent then supplies a stage where the diagonal is closed, giving separatedness there.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZQ](https://stacks.math.columbia.edu/tag/01ZQ) | `exists_isSeparated_baseChange_of_isLimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Diagonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
