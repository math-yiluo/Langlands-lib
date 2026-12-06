# The Segre presentation is surjective in each degree

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.SegrePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, the polynomial ring with a variable zᵢⱼ for each pair `(i, j) ∈ X × Y` maps to the Segre ring by zᵢⱼ ↦ xᵢyⱼ, the generator `gen` (`presentationAlgHom`). Total degree in the source goes to common degree in the target, giving a graded ring map, `presentation`. A monomial of left and right degrees both equal to d factors into d such generators: for positive d remove one variable from each block, and induct (`exists_list_prod_eq_monomial`). Lifting each monomial and summing with its coefficient gives a preimage in degree d of any homogeneous element (`surjective_gradedAddHom`). The resulting degreewise surjectivity in particular gives eventual surjectivity (`eventually_surjective_gradedAddHom`) for the Proj closed-immersion criterion. The kernel of the presentation is not computed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegrePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
