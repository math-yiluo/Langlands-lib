# A cover by nonvanishing opens implies stalk generation

Module `StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be an invertible module on a scheme `X` and `s` a family of global sections, with any index type. The theorem `generatesStalks_of_forall_exists_mem` proves `GeneratesStalks s` if every point lies in the nonvanishing open of at least one section. At such a point, that section alone spans the stalk: every germ is a scalar multiple of its germ, so a finite linear combination supported on that single index suffices.

The theorem uses no ampleness. The module docstring also announces the converse and a generating family with affine nonvanishing opens obtained from ampleness; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Generation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AmpleImmersionReduction.exists_generating_family_of_isAmple`, `Stacks.AmpleImmersionReduction.generatesStalks_iff_forall_exists_mem`, `Stacks.AmpleImmersionReduction.generatesStalks_of_isOpenCover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
