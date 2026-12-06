# The difference morphism of an inverse system

Module `StacksFrontier.Algebra.Homology.DerivedCategory.DerivedLimitHomologySequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a countable inverse system K in a preadditive category in which ∏ₙ Kₙ exists, `Stacks.DerivedLimit.inverseSystemDifference` is the endomorphism of the product whose n-th component is πₙ − fₙ₊₁πₙ₊₁, with transition fₙ₊₁ : Kₙ₊₁ → Kₙ. `map_inverseSystemDifference_comp_piComparison` shows that an additive functor with the target products intertwines the two difference maps via the canonical product comparison. Equality is checked after each target projection using additivity and naturality of the projections; the comparison need not be invertible. The cohomology exact sequence discussed in the module docstring is not asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/DerivedLimitHomologySequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.DerivedLimit.exists_cohomologySequence_of_isDerivedLimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
