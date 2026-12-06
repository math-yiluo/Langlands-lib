# A locally zero abelian presheaf sheafifies to zero

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.HigherDirectImageLocalVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J be a Grothendieck topology with `HasSheafify J AddCommGrpCat` and `J.HasSheafCompose (forget AddCommGrpCat)`. Suppose each section x of an abelian presheaf P restricts to zero on a covering sieve. For any map from P to a sheaf of abelian groups, separatedness makes the image of x zero, so every such map is zero. By the sheafification adjunction even the identity of the sheafification is zero. This is `isZero_presheafToSheaf_of_locallyZero`. The module docstring also announces vanishing criteria for higher direct images and the derived clause of Tag 0DCU, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/HigherDirectImageLocalVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SheafifiedHigherDirectImage.equalizerSieve_mem_of_presheafIso`, `Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_rightDerived_pushforward_of_isZero_sheafify`, `Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_rightDerived_pushforward_of_locallyZero`, `Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_sheafify_cohomologyPresheaf_of_cohomologyPresheafIso`, `Stacks.Topology.LocallyQuasiCompactZariskiSituation.isIso_properDerivedImageComparison_of_isZero_sheafifyCohomologyPresheaf`, `Stacks.Topology.LocallyQuasiCompactZariskiSituation.isIso_properDerivedImageComparison_of_locallyZero_cohomologyPresheaf`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
