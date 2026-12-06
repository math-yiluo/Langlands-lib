# Property (P) and left orthogonality to acyclic DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.LeftOrthogonalAcyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, `directSumShiftsInj` is the j-th coprojection into a direct sum of shifts of the regular right A-module, for an index type with decidable equality. The identity `lof_comp_shift_d` verifies compatibility with the shift sign. `leftOrthogonal_acyclic_directSumShifts` then applies left orthogonality of the individual shifts to their direct sum.

Given `PropertyPFiltration P`, `DifferentialGradedModule.leftOrthogonal_acyclic_of_propertyP` (Tag 09KM) gives Hom in K(A) from P to any acyclic object equal to zero. The starting stage is isomorphic to a sum of shifts, every successive quotient is a sum of shifts, and the admissible-filtration theorem passes orthogonality to P. The filtration is an input; the vanishing concerns homotopy classes, not DG maps before quotienting. The ring, the algebra, the modules and the index types live in one universe u.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KM](https://stacks.math.columbia.edu/tag/09KM) | `leftOrthogonal_acyclic_of_propertyP` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/LeftOrthogonalAcyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
