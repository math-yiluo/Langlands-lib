# Restricting a totalized presheaf tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.TotalComplexRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X`, an object U, and complexes A, B of module sheaves, the isomorphism `tensorTotalOverIso` identifies the restriction to the slice over U of the tensor total `tensorTotal X A B`, formed by totalizing before sheafification, with the tensor total over `X.over U` of the restricted complexes. Weak `AddCommGrpCat` sheafification and `WEqualsLocallyBijective` are assumed on both sites, with the sheaf tensor additive in each variable and the total complexes existing on both. The isomorphism is the restriction isomorphism `tensorComplexOverIso` for the alternative tensor construction, conjugated by the comparisons `tensorTotalIsoTensorComplex` on X and on the slice.

The module docstring announces two compatibility results between these comparisons and restriction; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.map_tensorTotalIsoTensorComplex_hom_tensorComplexOverIso`, `AlgebraicGeometry.RingedSite.map_tensorTotalIsoTensorComplex_inv_tensorTotalOverIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
