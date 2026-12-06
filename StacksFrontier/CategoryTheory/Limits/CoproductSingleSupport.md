# A coproduct with only one possibly nonzero summand

Module `StacksFrontier.CategoryTheory.Limits.CoproductSingleSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive category, if every summand except a specified one is a zero object, an existing coproduct of the family is isomorphic to that specified summand: `CategoryTheory.Limits.coprodIsoOfSingleSupport` gives `∐ A ≅ A i₀` for `A : ι → D` with `IsZero (A i)` for every `i ≠ i₀`. The map out of the coproduct is the identity on the chosen summand and zero on the others. The coproduct inclusion is its inverse by the universal property and the vanishing of the other summands.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Limits/CoproductSingleSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
