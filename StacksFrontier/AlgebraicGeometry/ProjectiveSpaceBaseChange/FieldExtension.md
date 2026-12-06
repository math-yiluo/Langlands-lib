# Restriction of scalars detects a zero module

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.FieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism of commutative rings R → S and an S-module, `isZero_restrictScalars_iff` proves that it is a zero object as an R-module after restricting scalars exactly when it is a zero object as an S-module. The underlying additive group is unchanged. The module docstring announces flat base change for the cohomology of projective space and the regularity statement over a field extension; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/FieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
