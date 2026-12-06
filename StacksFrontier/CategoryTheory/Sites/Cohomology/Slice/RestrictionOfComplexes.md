# Degreewise restriction of module complexes to a slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`overFunctor_additive` proves additivity of restriction of module sheaves to a slice, since its effect on a morphism is reindexing its section maps. `restrictComplex` applies this functor degreewise to an integer-indexed cochain complex on a ringed site, giving a cochain complex over the restricted structure sheaf. The construction is at the complex level, not a choice of derived resolution.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/RestrictionOfComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
