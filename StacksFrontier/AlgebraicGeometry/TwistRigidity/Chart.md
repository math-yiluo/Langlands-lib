# An isomorphism of module sheaves cancels on sections

Module `StacksFrontier.AlgebraicGeometry.TwistRigidity.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`iso_inv_app_hom_app`: for an isomorphism ε : M ≅ N of sheaves of modules over a sheaf of rings on an arbitrary site, applying ε.hom and then ε.inv to a section over any object V returns the original section. This follows by evaluating `ε.hom_inv_id` on sections. The module docstring also announces a chart endomorphism of twist data and lemmas about it; those are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistRigidity/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistRigidity.app_congr`, `Stacks.AlgebraicGeometry.TwistRigidity.app_eq_rec`, `Stacks.AlgebraicGeometry.TwistRigidity.chartEndo`, `Stacks.AlgebraicGeometry.TwistRigidity.iso_hom_app_inv_app`, `Stacks.AlgebraicGeometry.TwistRigidity.mapSection_chartEndo`, `Stacks.AlgebraicGeometry.TwistRigidity.mapSection_injective`, `Stacks.AlgebraicGeometry.TwistRigidity.mul_app_congr`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
