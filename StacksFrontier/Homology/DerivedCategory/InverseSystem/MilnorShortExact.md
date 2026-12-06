# Countable inverse limits as kernels of the difference map

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a tower F : ℕᵒᵖ ⥤ A in a preadditive category, whose terms have a product and which has a limit, `inverseSystemLimitKernelFork` uses the limit projections to define a map into the product killed by the difference map. Its universal property follows because a map into the product killed by the difference is precisely a compatible family of maps to the tower. The construction `inverseSystemLimitKernelForkIsLimit` therefore identifies the inverse limit as the kernel of the difference. The module docstring announces the Milnor short exact sequence for the cohomology of a derived limit, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `CategoryTheory.Limits.cokernelDesc_comp_kernelLift`, `CategoryTheory.Limits.isZero_X₂_of_shortExact`, `CategoryTheory.Limits.isZero_cokernel_of_isZero`, `CategoryTheory.Limits.isZero_limit_of_forall_isZero`, `CategoryTheory.Limits.shortExact_cokernelDesc_kernelLift`, `DerivedCategory.homology_shortExact_of_distinguished`, `DerivedCategory.isDerivedLimit_homology_shortExact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
