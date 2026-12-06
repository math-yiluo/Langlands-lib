# K-injectivity as vanishing in the homotopy category

Module `StacksFrontier.Homology.Injectives.KInjective.RightAdjointOfExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `ℤ`-indexed cochain complex `I` in an abelian category, `isKInjectiveHomotopyCategory_iff_isKInjective` states `IsKInjectiveHomotopyCategory I ↔ I.IsKInjective`: every morphism in the homotopy category from an acyclic complex to `I` is zero if and only if every chain map from an acyclic complex to `I` is null-homotopic. Every such morphism is the class of a chain map, and that class is zero exactly when the map is null-homotopic.

The module docstring also announces Tag 070G (a right adjoint of an exact functor, applied degreewise, preserves K-injective complexes) and its case of an exact equivalence; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/RightAdjointOfExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Injectives.isKInjective_mapHomologicalComplex_of_adjunction`, `Stacks.Injectives.isKInjective_mapHomologicalComplex_of_isEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
