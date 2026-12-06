# Homogeneous sections in the ungraded realization

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectSumSeparated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a sheaf of `ℤ`-graded algebras over a sheaf of rings `R` on a site, with the ring and graded pieces in the same section universe. Assume sheafification for presheaves of rings. The inclusion `A.ungradedIncl n` takes a local section of degree `n` to the corresponding section of the ungraded sheaf. `SheafOfModules.GradedAlgebra.ungradedIncl_add` and `ungradedIncl_naturality` state that this map is additive and commutes with restriction.

By `ungradedIncl_smul`, the image of `r • x` is the product of the image of `r` under the structure map with the image of `x` in the ungraded sheaf. This follows from the scalar-action formula in the ungraded presheaf and multiplicativity of the sheafification map. At the degree-zero unit this gives `ungradedIncl_smul_one`.

The module docstring describes separatedness and injectivity results that are not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 4 are kept. The 8 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedAlgebra.injective_ungradedUnit`, `SheafOfModules.GradedAlgebra.isSeparated_piece`, `Stacks.GradedAlgebra.injective_totalUnit`, `Stacks.GradedAlgebra.isSeparated_totalPresheaf`, `Stacks.directSumRestrict_apply`, `Stacks.directSum_section_ext`, `Stacks.isSeparated_directSum`, `Stacks.isSeparated_directSum_sheaves`.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
