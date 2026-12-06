# The local cohomology functor of a closed subset

Module `StacksFrontier.RingTheory.Dualizing.LocalCohomology.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal I of a commutative ring A, `localCohomologyFunctor` sends an object of D(A) to the full subcategory of objects with I-power-torsion cohomology. It is the functor selected by the right adjoint construction for the inclusion of that subcategory, expressing local cohomology with support on V(I).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6Q](https://stacks.math.columbia.edu/tag/0A6Q) | `localCohomologyFunctor` | the functor |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalCohomology/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
