# Graded rings of local sections of a sheaf graded algebra

Module `StacksFrontier.AlgebraicGeometry.RelativeProjBridge.SectionRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an open U, `sectionPieces` takes the sections of each nonnegative-degree module sheaf. The sheaf multiplication and unit make their external direct sum `sectionRing` a commutative ring using the graded ring construction. The internally graded pieces `grading` are the images of the summands; the corresponding decomposition and internal multiplication give a graded ring.

`strHom` sends a base function r to r times the unit in degree zero. Multiplying a homogeneous summand by this element gives its original scalar multiplication by r, and `strHom_mul_apply` proves the same formula on each component of an arbitrary element of the direct sum. The construction supplies the local section rings and their structure maps for Tag 01NN, without the restriction or gluing step.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `instGCommRing` | graded rings of local sections |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `strHom` | graded rings of local sections |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `strHom_apply` | graded rings of local sections |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjBridge/SectionRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 25 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.gOne_def`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
