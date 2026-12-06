# The tensor right unit and the tensor bicomplex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.TensorOfStrictlyPerfectComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site `(C, J)` such that `AddCommGrpCat` sheafification exists and `J.WEqualsLocallyBijective AddCommGrpCat`. For a sheaf of modules M over `ringSheaf R`, the isomorphisms `sheafTensorUnitIso` and `sheafTensorUnitIsoRight` identify M ⊗ O, the sheaf tensor of M with the structure module on its right, with M itself. Both are the sheafification of the presheaf right unitor followed by the sheafification counit, an isomorphism on a sheaf; the second is the same composite written with the local instance `monoidalPresheavesOfModules` instead of a `let`. Under additivity of the sheaf tensor in each variable and existence of the termwise bifunctor complexes, the abbreviation `tensorBicomplex` gives the bicomplex of sheaf tensors Kᵗ ⊗ Lʳ of two cochain complexes.

The module docstring announces that the total tensor complex of two strictly perfect complexes is strictly perfect (Tag 09J8), together with a left unitor, the identification of finite free modules with finite direct sums and lemmas on direct summands of finite free modules; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/TensorOfStrictlyPerfectComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 4 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
