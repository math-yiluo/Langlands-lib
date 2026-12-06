# Injectivity in degree one under pushforward

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpFirstCohomologyInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism q : Y′ → Y and a sheaf of modules G on Y′, there exists a semilinear injection H¹(Y, q_*G) → H¹(Y′, G), over the pullback map on rings of global sections (`exists_injective_firstCohomology_pushforward`). The proof embeds G into an injective sheaf I, uses that q_* I has vanishing first cohomology, and compares quotients of global sections from the two short exact sequences. In such a sequence, if the middle object's first cohomology vanishes, the first cohomology of the first object identifies with the cokernel of the map on global sections to the third (`exists_firstCohomology_equiv_quotient`).

If q^♯ is an isomorphism, so that 𝒪_Y ≅ q_* 𝒪_Y′, the injection applies to structure-sheaf cohomology (`exists_injective_firstCohomology`). For Y over Spec B, `length_firstCohomology_le_of_isIso_c` gives length_B H¹(Y, 𝒪_Y) ≤ length_B H¹(Y′, 𝒪_Y′).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpFirstCohomologyInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
