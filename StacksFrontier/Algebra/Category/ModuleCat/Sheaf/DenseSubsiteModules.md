# Restriction of a ring sheaf to a dense subsite

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DenseSubsiteModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `v : C ⥤ C'` exhibit `(C, J)` as a dense subsite of `(C', K)`. For a sheaf `R` of rings on `(C', K)`, `Stacks.DenseSubsiteModules.ringRestriction J K v R` is the sheaf of rings obtained by restricting sections along `v`. The definition is the value at `R` of Mathlib's continuous sheaf pushforward for ring-valued sheaves. The module docstring also describes the restriction functor on sheaves of modules, its full faithfulness, the comparison equivalence and the compatibility of restriction with slices; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 59 declarations of the source file 1 are kept. The 58 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
