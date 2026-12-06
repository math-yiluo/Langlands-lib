# Coproducts over empty index types and disjoint unions

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ShortComplexDiagramHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isInitial_coproduct_of_isEmpty`: a coproduct indexed by an empty type is initial, since there are no component maps to specify. `coproductSumIso`: in a category with zero morphisms, binary biproducts and the three coproducts concerned, the coproduct over the disjoint union of two index types is isomorphic to the binary biproduct of their two coproducts. Its injections go first into the corresponding coproduct and then into that biproduct summand. The universal properties prove the comparison. The module docstring announces statements on the homology of diagrams of short complexes; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ShortComplexDiagramHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.cokernelInlIso`, `Stacks.Cohomology.preservesColimitsOfShape_shortComplexFunctor`, `Stacks.Cohomology.preservesColimitsOfShape_shortComplex_homologyFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
