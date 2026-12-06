# From slice generators to trivializations on open subschemes

Module `StacksFrontier.AlgebraicGeometry.StalkFreeBridge.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.StalkFreeBridge.trivializationOfGeneratingSections`: a family G of generating sections for the slice restriction M.over U whose free-module map `G.π` is invertible gives a `LocallyFreeRank.Trivialization` of M on U (Tag 01C9), an isomorphism of the restriction of M to the open subspace with a free module. `restrictModIso` identifies that restriction with Mathlib's restriction along `U.ι`. The slice equivalence (`overEquivFunctor`) carries the restricted module to its geometric restriction and carries the unit module to the unit (`overEquivUnitIso`). Because the equivalence preserves colimits (`preservesColimitsOfSize_overEquivFunctor`), it also carries free modules on generators to the corresponding free modules on the open subscheme. The construction preserves the indexing type of the generators (`trivializationOfGeneratingSections_ι`). The module docstring also announces a version for locally free local generators data, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkFreeBridge/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.StalkFreeBridge.trivializationOfIsLocallyFreeData`, `Stacks.StalkFreeBridge.trivializationOfIsLocallyFreeData_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
