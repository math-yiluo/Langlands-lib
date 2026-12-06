# Relative K-flatness for a bifunctor

Module `StacksFrontier.Homology.DerivedTensor.KFlatDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a bifunctor `F : A ⥤ B ⥤ D` additive in each variable, with `A`, `D` abelian, `B` preadditive and the required total complexes available, `totRight F G` fixes the second cochain complex `G` and sends `K` to the total complex of the double complex `(p, q) ↦ F(K^p, G^q)`. The class `IsKFlat F G` requires this total complex to be acyclic whenever `K` is acyclic. It is a condition relative to the supplied `F`. The module docstring also announces the descent of `totRight F G` to derived categories for K-flat `G` (Tag 06YP) and its triangulated structure; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedTensor/KFlatDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 4 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
