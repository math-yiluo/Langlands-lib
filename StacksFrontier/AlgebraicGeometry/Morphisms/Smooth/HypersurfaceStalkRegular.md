# Regular local rings cut out by one parameter

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.HypersurfaceStalkRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If A is a regular local ring and `φ : A ↠ B` has kernel `(x)` with `x ∈ 𝔪_A \ 𝔪_A²`, then B is a regular local ring (`IsRegularLocalRing.of_surjective_of_ker_eq_span_singleton`).

For a scheme morphism `f : Z ⟶ Y` surjective on stalks and a point z with 𝒪_{Y,f z} regular, the same criterion for the stalk map 𝒪_{Y,f z} → 𝒪_{Z,z} gives regularity of 𝒪_{Z,z} (`AlgebraicGeometry.isRegularLocalRing_stalk_of_ker_stalkMap_eq_span_singleton`).

A quotient of a regular local ring by the indicated parameter is regular. The first isomorphism theorem identifies that quotient with B, so regularity transports to B. The stalk result applies this argument to the specified stalk map; it asserts regularity, not smoothness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/HypersurfaceStalkRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
