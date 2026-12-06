# Coordinate formulas for cone maps

Module `StacksFrontier.Algebra.DGA.ConeRotate`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : K ⟶ L of right differential graded modules, the cone has coordinates L × K. The three simp theorems `DifferentialGradedModule.coneIncl_toFun_apply`, `coneProj_toFun_apply` and `coneObject_d_apply` identify the inclusion with l ↦ (l, 0), the projection to K[1] with (l, k) ↦ k, and the differential with (l, k) ↦ (dₗl + f(k), −dₖk). Each equality holds by definition.

The module docstring describes the rotation of cone triangles and the homotopy equivalence behind it; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/ConeRotate.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 3 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
