# Euler characteristic additivity from hypotheses on the outer terms

Module `StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.TwoOutOfThree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 0 → F₁ → F₂ → F₃ → 0 be a short exact sequence of modules on a scheme over a field k. In any fixed degree n, `finiteDimensional_cohomologyOverField_of_shortExact` shows that finite dimensionality of both outer cohomologies implies finite dimensionality of the middle one. It uses the linear-algebra lemma `Module.finiteDimensional_of_exact`: a vector space in an exact sequence between two finite-dimensional ones is finite-dimensional, by restricting the second map to its range. The corresponding zero-object statement is `isZero_cohomologyOverField_of_shortExact`.

If the outer cohomologies are finite dimensional in degrees less than N and vanish from N onwards, these statements supply the same two properties for the middle term. Additivity of the alternating finrank sums then follows from the long exact sequence, via `finsum_alternating_finrank_cohomologyOverField_add_of_shortExact_of_outer`. For proper structural morphism and coherent terms, `eulerCharacteristic_add_of_shortExact_of_outer` gives additivity of the library's Euler characteristic. Only finiteness and vanishing are inferred for the middle term; coherence of all three terms is assumed in this last formulation, and properness and coherence are not used in its proof. `finiteDimensional_of_isZero` supplies finite dimensionality in the degrees from N on.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharAdditivity/TwoOutOfThree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
