# Universe lifting preserves perfect complexes and modules

Module `StacksFrontier.Homology.Devissage.DerivedHomCoproductsLargeUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an \(R\)-module derived category over a commutative ring, `isPerfect_uliftFunctor` shows that enlarging the module universe preserves perfectness. Given a bounded representative with finite projective terms, apply the module universe lift to that complex: it preserves the zero terms outside the bounds and finite projectivity in each degree. The derived comparison transports the isomorphism from the perfect representative. `isPerfectModule_ulift` applies the complex result to a module in degree zero using compatibility with placement in a single degree. Both module universes have their derived categories. The module docstring also announces that `RHom_R(A, -)` preserves direct sums and that `ULift A` is a compact separator; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Devissage/DerivedHomCoproductsLargeUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `StacksDraft.CompactDevissage.preservesColimitsOfShape_discrete_derivedHom_largeUniverse`, `StacksDraft.CompactDevissage.preservesColimitsOfShape_discrete_derivedHom_standard`, `StacksDraft.Perfect.hasCoproducts_derivedCategory_moduleCat`, `StacksDraft.Perfect.hasExactLimitsOfShape_discrete_nat_moduleCat`, `StacksDraft.Perfect.isCompactObject_derived_single_ulift`, `StacksDraft.Perfect.isCompactObject_uliftRegularModule`, `StacksDraft.Perfect.isSeparator_uliftRegularModule`, `StacksDraft.Perfect.isWeakTriangulatedGenerator_uliftRegularModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
