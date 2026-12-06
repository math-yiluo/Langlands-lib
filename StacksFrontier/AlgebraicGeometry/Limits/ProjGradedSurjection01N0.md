# Proj of a surjective graded homomorphism

Module `StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a surjective homomorphism `f : A → B` of ℕ-graded commutative rings, `gradedAddHom_surjective_of_surjective` obtains a homogeneous lift of each homogeneous element by taking the matching component of any preimage. This gives `irrelevant_le_map_of_surjective`, so the induced map `Proj B → Proj A` is defined everywhere. `away_map_surjective_of_surjective` proves surjectivity on the degree-zero localized rings of the standard charts by lifting the numerator in its degree. The chart square over `D₊(s)` is cartesian, and `pullback_snd_of_isPullback` moves a property that respects isomorphisms from any cartesian square to the canonical base change, so each restricted map is the spectrum of a surjection; locality on the target gives `isClosedImmersion_map_of_surjective'` (Stacks 01N0 part (2)). The theorem assumes surjectivity of the whole homomorphism, not merely surjectivity in sufficiently large degrees.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProjGradedSurjection01N0.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
