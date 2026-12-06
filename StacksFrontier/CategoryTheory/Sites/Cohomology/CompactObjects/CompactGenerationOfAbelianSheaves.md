# An additive equivalence induces a derived equivalence

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.CompactObjects.CompactGenerationOfAbelianSheaves`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Cohomology.isEquivalence_mapDerivedCategory`: an additive equivalence F between abelian categories (with derived categories) induces an equivalence `F.mapDerivedCategory` of their derived categories. Its inverse is additive, so the equivalence extends degreewise to cochain complexes; both functors on complexes preserve quasi-isomorphisms, and the equivalence passes to the localizations.

The module docstring announces the compact generation of the derived category of abelian sheaves and the identification of abelian sheaves with modules over the constant sheaf `ℤ`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/CompactObjects/CompactGenerationOfAbelianSheaves.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
