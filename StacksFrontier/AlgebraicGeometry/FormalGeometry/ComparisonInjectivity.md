# Prime-ideal tests on an affine open

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.ComparisonInjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a point y of an affine open W, `mem_primeIdealOf_of_notMem_basicOpen` says that a section whose basic open omits y belongs to the prime of Γ(X,W) corresponding to y. It applies the spectrum description of basic opens.

If y lies in the support of closed-subscheme ideal data I, `ideal_le_primeIdealOf_of_mem_support` shows that the ideal I(W) is contained in that prime. A section of I(W) vanishes on the subscheme, so its basic open misses y and the first test applies. The kernel of the comparison map of Tag 0EG2 and its injectivity criterion, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/ComparisonInjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.adicProj_app_apply_eq_zero_iff`, `Stacks.Algebraization.comparisonAt_apply_eq_zero_iff`, `Stacks.Algebraization.germ_eq_zero_of_comparisonAt_apply_eq_zero`, `Stacks.Algebraization.germ_eq_zero_of_forall_mem_idealPowerMultiple`, `Stacks.Algebraization.isFiltered_opensNearVanishing`, `Stacks.Algebraization.kernelSubmodule_cokernel_π_ι`, `Stacks.Algebraization.mono_comparisonMap_of_forall`, `Stacks.Algebraization.mono_comparisonMap_of_forall_germ_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
