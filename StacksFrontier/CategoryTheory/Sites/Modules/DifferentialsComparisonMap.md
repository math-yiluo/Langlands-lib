# Underlying ring sheaf of a commutative ring sheaf

Module `StacksFrontier.CategoryTheory.Sites.Modules.DifferentialsComparisonMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings `O : Sheaf J CommRingCat.{u}` on a site `(C, J)` with `C : Type u`, `Stacks.Sheaves.Differentials.ringSheaf O` regards `O` as a sheaf of rings by composing with the forgetful functor `CommRingCat ⥤ RingCat`. This assumes `J.HasSheafCompose` for that functor. The definition supplies the coefficient sheaf for module sheaves; it does not construct a comparison of differentials.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 1 are kept. The 34 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
