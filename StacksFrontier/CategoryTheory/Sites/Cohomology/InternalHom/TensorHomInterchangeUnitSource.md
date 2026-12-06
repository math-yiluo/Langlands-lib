# Tensor–Hom interchange at a one-degree unit complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchangeUnitSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

When the source E of internal Hom is concentrated in one degree k at the structure sheaf, with a specified trivialization, the tensor–Hom interchange map is an isomorphism of complexes (`isIso_tensorHomInterchange_of_unit`). Internal Hom out of E identifies with a reindexing of the target complex by `homUnitReindexIso`. The square `tensorHomInterchange_comp_homUnitReindexIso` shows that the interchange map becomes the corresponding reindexing comparison `tensorTotalReindexIso₂` for total tensor, as checked on local evaluations at the unit section and pure tensors. The quasi-isomorphism conclusion `tensorHomInterchange_quasiIso_of_unit` follows from actual invertibility and provides the base case for extending to strictly perfect sources.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeUnitSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
