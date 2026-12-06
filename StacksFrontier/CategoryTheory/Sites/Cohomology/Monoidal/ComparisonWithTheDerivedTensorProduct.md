# Comparing the monoidal tensor with the derived bifunctor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.ComparisonWithTheDerivedTensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedTensorBifunctorIso`: for a small ringed site with commutative coefficients, the stated sheafification and local-bijectivity assumptions, and a chosen derived category of modules, the tensor product of `derivedMonoidal R` is naturally isomorphic to the derived tensor bifunctor `derivedBifunctor (curriedTensor (Mod R))`. Both descend the same tensor on the K-flat objects of the homotopy category. The isomorphism is the generic comparison `CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso` applied to the site’s K-flat resolutions `exists_kFlat_resolution R`. The module docstring also announces an identification by `rfl` with Mathlib's localized tensor bifunctor, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/ComparisonWithTheDerivedTensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.DerivedMonoidal.curriedTensor_eq_derivedLocalizedTensor`, `Stacks.SheafOfModules.DerivedMonoidal.curriedTensor_mod_eq_sheafTensor`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
