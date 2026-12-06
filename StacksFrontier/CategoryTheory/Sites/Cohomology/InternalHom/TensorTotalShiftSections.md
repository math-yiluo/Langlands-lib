# The cohomological shift comparison on local pure tensors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorTotalShiftSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`tensorTotalShiftIso₂_tensorTotalSection` states that the comparison `tensorTotalShiftIso₂` between total tensor with a shifted second complex and the corresponding shift of total tensor multiplies a local pure tensor by (−1)^{tk}, where t is its first-factor degree and k is the shift. It moves the second degree from r to r+k in the original complex. The proof computes the shift map on presheaf summand inclusions and passes to their local section images under sheafification, using `tensorTotalSectionAt_eq_unit_ι`, which writes a local pure tensor in any total degree as the sheafification unit applied to a summand inclusion. This is the signed comparison for an actual cohomological shift, rather than sign-free reindexing.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalShiftSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
