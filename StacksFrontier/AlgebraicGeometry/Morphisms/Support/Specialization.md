# Support of a quasi-coherent module is stable under specialization

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.Specialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The support of a quasi-coherent module on a scheme is stable under specialization (`AlgebraicGeometry.Scheme.Modules.stableUnderSpecialization_supp`). Choose an affine neighborhood of the specialization, which also contains the general point. On that neighborhood use the identification with the support of the section module: nonvanishing at the smaller prime implies nonvanishing at a prime containing it. No finite-type assumption or closedness of support is asserted.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05AC](https://stacks.math.columbia.edu/tag/05AC) | `stableUnderSpecialization_supp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/Specialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
