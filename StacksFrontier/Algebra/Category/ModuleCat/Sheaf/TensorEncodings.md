# The underlying ring presheaf of a commutative ring sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorEncodings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site with topology J. If forgetting commutativity sends sheaves to sheaves, `Stacks.SheafOfModules.TensorEncodings.isSheaf_structureRingPresheaf` supplies the sheaf condition on the underlying presheaf of rings, in the form that `Stacks.SheafOfModules.TensorSheafification.structureSheaf` takes. The proof applies that hypothesis directly to the sheaf condition of O.

The module docstring also discusses tensor comparisons and transport of exactness and colimits. The only result here is this sheaf condition.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
