# Images of maximal ideals under stalk surjections

Module `StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionCotangent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Y` be surjective on stalks, `x ∈ X`, and `h : 𝒪_(Y, f(x)) → 𝒪_(X, x)` the stalk map. `AlgebraicGeometry.map_maximalIdeal_stalkMap` shows that the extended ideal `h(𝔪_(f(x)))𝒪_(X, x)` equals `𝔪_x`, by the maximal-ideal formula for a surjection of local rings. If a set T generates `𝔪_(f(x))`, `span_image_stalkMap_eq_maximalIdeal` says that `h(T)` generates `𝔪_x`, since mapping an ideal commutes with taking the ideal spanned by a set. The map on maximal ideals and the statements on cotangent spaces that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionCotangent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.coe_stalkMapOnMaximalIdeal`, `AlgebraicGeometry.exists_mem_maximalIdeal_stalkMap_eq`, `AlgebraicGeometry.span_image_toCotangent_stalkMap_eq_top`, `AlgebraicGeometry.stalkMapOnMaximalIdeal`, `AlgebraicGeometry.surjective_stalkMapOnMaximalIdeal`, `AlgebraicGeometry.surjective_toCotangent_stalkMap`, `Submodule.span_eq_top_of_ideal_span_image_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
