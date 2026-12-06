# Naturality of the sheafification comparison on stalks

Module `StacksFrontier.AlgebraicGeometry.SheafifyStalk.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For presheaves P and Q of objects in a category with the specified colimits and a terminal object, on a space whose open site admits weak sheafification in that category, the canonical stalk comparison with sheafification commutes with every presheaf morphism P → Q (`stalkSheafifyIso_naturality`, for the comparison `stalkSheafifyIso`). It is the naturality square of the sheafification unit after applying the stalk functor at a point. The module docstring also announces stalk comparisons for the sheaf inverse image and for the pullback of modules, and further naturality statements, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafifyStalk/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafifyStalk.isRightAdjoint_presheafOfModules_pushforward`, `Stacks.SheafifyStalk.stalkInverseImageIso`, `Stacks.SheafifyStalk.stalkInverseImageStructureSheafIso`, `Stacks.SheafifyStalk.stalkModulesPullbackIso`, `Stacks.SheafifyStalk.stalkPullbackHom_naturality`, `Stacks.SheafifyStalk.stalkPushforward_naturality`, `Stacks.SheafifyStalk.stalkSheafPullbackIso`, `Stacks.SheafifyStalk.stalkSheafPullbackIso_inv`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
