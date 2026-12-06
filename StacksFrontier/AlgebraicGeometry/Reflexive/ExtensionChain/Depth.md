# A pointwise depth criterion for Serre's condition on sheaves

Module `StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module sheaf on a scheme, `sheafHasPropertySk_of_forall` gives the sheaf version of Serre's condition Sₖ from the depth inequality at every stalk. The hypothesis compares the minimum of k and the support dimension of the stalk with the depth at the maximal ideal of the local ring. The proof identifies the stalk module structure in the sheaf condition with the one used to state the pointwise inequalities. It does not itself establish any depth bound: the module docstring announces depth and Serre's condition (S₂) for reflexive modules, and the converse of this criterion, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Reflexive/ExtensionChain/Depth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 3 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ReflexiveModules.depth_stalk_ge_two_of_isReflexive`, `Stacks.AlgebraicGeometry.ReflexiveModules.isFinitePresentation_dualSheaf`, `Stacks.AlgebraicGeometry.ReflexiveModules.le_depth_stalk_of_le_depth`, `Stacks.AlgebraicGeometry.ReflexiveModules.min_supportDim_le_depth_of_sheafHasPropertySk`, `Stacks.AlgebraicGeometry.ReflexiveModules.min_two_supportDim_le_depth_of_isReflexive`, `Stacks.AlgebraicGeometry.ReflexiveModules.sheafHasPropertySk_two_of_isReflexive`, `Stacks.AlgebraicGeometry.ReflexiveModules.withBot_lt_one_le_zero`, `Stacks.AlgebraicGeometry.ReflexiveModules.withBot_lt_succ_le`, `Stacks.AlgebraicGeometry.ReflexiveModules.withBot_lt_two_le_one`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
