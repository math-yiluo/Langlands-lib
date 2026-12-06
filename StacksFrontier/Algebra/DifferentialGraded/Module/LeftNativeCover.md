# Two-cell covers of left differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.LeftNativeCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra A over a commutative ring R and a left differential graded A-module N, `DifferentialGraded.LeftModule.exists_cover` (Tag 09KN for left modules) builds a surjection f onto N from a direct sum ⨁ᵢ Q_{kᵢ} of cells (`twoCellSum A k b`) that also lifts every cocycle to a cocycle, preserving degree for a homogeneous cocycle. Its source sits in an admissible short exact sequence 0 → ⨁ᵢ A[−kᵢ−1] → ⨁ᵢ Q_{kᵢ} → ⨁ᵢ A[−kᵢ] → 0 (`twoCellSum_isAdmissibleShortExact`). Here admissibility (`IsAdmissibleMono`, `IsAdmissibleEpi`, `IsAdmissibleShortExact`) means splitting by maps of graded left modules (`GradedHom`); the retractions and sections need not preserve the differential.

For each homogeneous element m of degree k, a two-cell summand has generators x and y in degrees k and k+1, and differential d x = y, d y = 0. The cover `freeCover` sends those generators to m and d m. The signed Leibniz rule gives the off-diagonal term in d(a x), implemented through `cellParity` by the parity operator on A; its anticommutation with the differential ensures that the full differential squares to zero. Each homogeneous cocycle also indexes a summand in which that off-diagonal term is switched off. Its x generator is itself a cocycle and maps to the required cocycle. A general cocycle is a finite sum of homogeneous cocycles (`induction_cocycle`), so degreewise lifting suffices.

In either cell kind, the inclusion of the y-summands and projection to the x-summands give the admissible extension. The grading and splitting do not depend on the cell-kind flag. The construction works directly with left modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JT](https://stacks.math.columbia.edu/tag/09JT) | `IsAdmissibleMono` | part (1) |
| [09JT](https://stacks.math.columbia.edu/tag/09JT) | `IsAdmissibleEpi` | part (2) |
| [09JT](https://stacks.math.columbia.edu/tag/09JT) | `IsAdmissibleShortExact` | part (3) |
| [09KN](https://stacks.math.columbia.edu/tag/09KN) | `exists_cover` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/LeftNativeCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 86 declarations of the source file 80 are kept. The 6 left out are not needed by the results for which the extract is made: `DifferentialGraded.LeftModule.Hom.toGradedHom`, `DifferentialGraded.LeftModule.IsAdmissibleEpi.surjective`, `DifferentialGraded.LeftModule.IsAdmissibleMono.injective`, `DifferentialGraded.LeftModule.directSumShifts_d_eq`, `DifferentialGraded.LeftModule.lof_apply_ne`, `DifferentialGraded.LeftModule.lof_apply_same`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
