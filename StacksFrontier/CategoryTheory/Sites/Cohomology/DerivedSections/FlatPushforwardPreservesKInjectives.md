# An exact left adjoint ensures preservation of K-injectives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.FlatPushforwardPreservesKInjectives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsKInjectiveHomotopyCategory` requires all maps in the homotopy category from acyclic complexes to the given complex to vanish. For additive functors v ⊣ u between abelian categories A and B, `mapHomologicalComplexAdjunction` transports the adjunction to integer-indexed cochain complexes by the componentwise Hom bijection.

If v preserves finite limits and finite colimits, `rightAdjoint_preserves_isKInjective` proves that degreewise u preserves this K-injectivity condition. A map from an acyclic complex M to u(I) in the homotopy category lifts to a chain map, which `mapHomologicalComplexAdjunction` transposes to a chain map from the degreewise v-image of M to I; exactness makes that image acyclic, so the transpose is null-homotopic, and applying u to the homotopy shows the original map is zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/FlatPushforwardPreservesKInjectives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
