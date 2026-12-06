# Evaluating the kernel inclusion on sections

Module `StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections.KernelSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings R on a site, a morphism α : M → N of sheaves of R-modules and an object V of the site, `evaluation_additive` gives additivity of evaluation. `mono_evaluation_map_kernel_ι` uses preservation of finite limits by evaluation to show that the kernel inclusion remains monic on evaluation, and `injective_kernel_ι_app` expresses this as injectivity on sections. `app_kernel_ι_app` says that applying α to the image in M of a section of its kernel gives zero, by evaluating the kernel equation. The identification of the sections of the kernel with the kernel of the map on sections, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafSections/KernelSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.kernelSectionsIso`, `Stacks.SheafOfModules.kernelSectionsIso_inv_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
