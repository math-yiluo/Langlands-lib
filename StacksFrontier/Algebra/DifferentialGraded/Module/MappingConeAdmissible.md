# The admissible short exact sequence of a mapping cone

Module `StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeAdmissible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : K → L of right DG modules over a DG algebra over a commutative ring, `DifferentialGradedModule.mappingCone_isAdmissibleShortExact` proves that L → C(f) → K[1] is admissible short exact. The first coordinate projection `mappingConeGradedFst` retracts the inclusion, and the second coordinate injection `mappingConeGradedInr` sections the projection. The kernel of each projection is the complementary coordinate; `mappingConeCompatibleSplittings` packages the split graded sequence. The splitting maps need not commute with the differential.

`associatedTriangle_mappingCone_eq` identifies the associated triangle in the homotopy category with the displayed triangle whose last arrow is f[1] in the convention of this file. The differential of a second-coordinate vector (0,x) has first coordinate f(x), so the connecting map from these splittings is the shifted f.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KB](https://stacks.math.columbia.edu/tag/09KB) | `mappingCone_isAdmissibleShortExact` | the admissible short exact sequence |
| [09KB](https://stacks.math.columbia.edu/tag/09KB) | `associatedTriangle_mappingCone_eq` | the associated triangle |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/MappingConeAdmissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
