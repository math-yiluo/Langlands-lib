# Monoidal comparison of derived-category models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.DerivedModelComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two chosen derived-category models of sheaves of modules on the same ringed site, `modelEquivMonoidal` equips the comparison equivalence functor with a strong monoidal structure for the two `derivedMonoidal` structures. It applies the comparison of monoidal localizations using the common existence of K-flat resolutions. The two models may have different derived-category universes; the input is the same module category and tensor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedModelComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
