# Compatibility of the derived tensor comparison on K-flat models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.DerivedTensorReseatConstraints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

R is a sheaf of commutative rings on a small site, with sheafification, `WEqualsLocallyBijective` and a derived category of modules assumed. `kFlat_tensor_complexes` and `kFlat_tensorUnit_complexes` give closure of K-flat complexes under tensoring with each other and include the unit complex in the K-flat class. `derivedTensorBifunctorIso_hom_app_app_eq` identifies the components of the comparison with the underlying derived monoidal tensor comparison.

Given a prescribed ringed-site derived tensor product T and K-flat complexes K, L, `reseatIso_comp_comparison` says that the tensor transport from the derived monoidal structure to T, followed by the T-comparison to the class of the ordinary tensor of K, L, is the usual K-flat model comparison of the derived monoidal structure. `reseatIso_trans_hom` expands the transport into its two halves, and `derivedBifunctorTensorIso_comp_comparison` says that the second half followed by the T-comparison is the two-sided K-flat comparison of `derivedBifunctor`; chaining these with `derivedTensorBifunctorIso_hom_app_app_eq` proves `reseatIso_comp_comparison`. The module docstring also announces the associativity, commutativity and unit clauses of Tag 0FPT as equations, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedTensorReseatConstraints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 7 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
