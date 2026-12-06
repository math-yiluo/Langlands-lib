# Comparing the two tensor totalizations

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.TotalComplexComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site `X` with weak `AddCommGrpCat` sheafification and `WEqualsLocallyBijective`, there are two constructions of the tensor complex of two complexes of module sheaves: `tensorComplex`, which sheafifies the pointwise tensor bicomplex `presheafTensorBicomplex` termwise and then totalizes, and `tensorTotal`, which forms its presheaf total and then sheafifies each degree. Assuming the sheaf tensor additive in each variable and the total complexes existing, the isomorphism `tensorTotalIsoTensorComplex` identifies them. It is the inverse of `HomologicalComplex₂.TotalMap.totalIso` for sheafification, which preserves the coproduct of the terms of each fixed total degree because it is a left adjoint (`tensorComparisonSheafifyPreservesCoproducts`).

The theorem `tensorTotalIsoTensorComplex_naturality` gives compatibility with a pair of cochain maps. It follows from `totalIso_naturality` and the map comparisons `tensorTotalMap_eq_sheafifyTotalMap` and `mapBifunctorMap_eq_totalMapSheafify`, which identify the two induced tensor maps with totalization followed by sheafification, and sheafification (`sheafifyBicomplex`) followed by totalization, of the presheaf bicomplex map `presheafTensorBicomplexMap`.

The module docstring also lists among the main results the identification, on objects, of the sheaf tensor bicomplex with the sheafified presheaf one; that lemma is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.mapBicomplex_presheafTensorBicomplex`, `AlgebraicGeometry.RingedSite.naturality_of_map_eq`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
