# Maps in a single total degree of a tensor complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorTotalDegreeFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A family of maps B^q → B′^q need not commute with the complex differentials. It nevertheless induces a map `tensorTotalDegreeFamilyMap` in each fixed degree n from Tot(A ⊗ B) to Tot(A ⊗ B′), acting by the corresponding map on the second factor of each summand with indices adding to n. The construction first assembles the corresponding component maps before sheafification (`tensorTotalDegreePresheafMap`) and then sheafifies.

The file gives the formula on local pure tensors (`tensorTotalDegreeFamilyMap_tensorTotalSectionAt`), the corresponding extensionality test (`tensorTotal_degree_hom_ext`), compatibility with composition by maps of complexes on either side (`tensorTotalMap_comp_tensorTotalDegreeFamilyMap`, `tensorTotalDegreeFamilyMap_comp_tensorTotalMap`), and the identity and addition laws (`tensorTotalDegreeFamilyMap_id`, `tensorTotalDegreeFamilyMap_add`). It does not turn an arbitrary degreewise family into a morphism of complexes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalDegreeFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
