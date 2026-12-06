# Direct sums and higher direct images of modules

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImage.ModuleDirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated morphism of schemes f and p ∈ ℕ, `Stacks.AlgebraicGeometry.HigherDirectImage.preservesColimitsOfShape_discrete_rightDerived` shows that the p-th right-derived direct-image functor on sheaves of modules preserves direct sums indexed by any type in the universe of the schemes. The comparison with abelian higher direct image, along the abelian direct image `abelianPushforward f`, reduces this to the direct-sum theorem for sheaves of abelian groups. Forgetting the module structure preserves the relevant sums and reflects isomorphisms, so the comparison is also invertible for modules. The local instance `hasColimitsOfShape_discrete_sheafAb` supplies direct sums, indexed by types of the scheme universe, of abelian sheaves on the Zariski site of a scheme.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImage/ModuleDirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImage.abelianPushforward_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
