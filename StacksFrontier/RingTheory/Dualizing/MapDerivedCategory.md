# Natural isomorphisms and equivalences on derived categories

Module `StacksFrontier.RingTheory.Dualizing.MapDerivedCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For exact additive functors between abelian categories with derived categories, `mapDerivedCategoryNatIso` lifts a natural isomorphism to the termwise induced derived functors. `mapDerivedCategoryCompNatIso` lifts an isomorphism `F ⋙ G ≅ H` to `F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory`; `mapDerivedCategoryComp` identifies the derived functor of that composite with the composite of the derived functors. The proofs descend the corresponding isomorphisms of cochain-complex functors through localization at quasi-isomorphisms.

`mapDerivedCategoryEquivalenceOfEquivalence` obtains an equivalence of derived categories from an equivalence of abelian categories whose functor and inverse are additive and exact. Its functors are induced by the corresponding componentwise equivalence on complexes, localized at quasi-isomorphisms.

The module docstring also announces that restriction of scalars along the identity induces the identity; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/MapDerivedCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.mapDerivedCategoryIdIso`, `Dualizing.mapDerivedCategoryIsoFromNatIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
