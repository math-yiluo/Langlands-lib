# Sign-free reindexing in the second factor of a total tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorTotalReindexSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Reindexing the second complex by an integer k before forming the total tensor agrees with reindexing the resulting total complex by k: `tensorTotalReindexIso₂` is an isomorphism Tot(A ⊗ reindexBy Z k) ≅ reindexBy (Tot(A ⊗ Z)) k. Here the reindexing changes degrees without the differential signs of a cohomological shift. The comparison is built from the comparison with the shift, and `tensorTotalReindexIso₂_tensorTotalSection` shows that it sends a pure tensor of bidegree (t,r) to the same sections in bidegree (t,k+r) of the original total complex, with no sign: the three signs met in the proof cancel. The file also gives the isomorphism `tensorTotalMapIso₂` on total complexes induced by an isomorphism of the second factor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalReindexSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
