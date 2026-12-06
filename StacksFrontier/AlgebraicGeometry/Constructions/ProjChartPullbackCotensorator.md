# The successor comparison for pullback of tensor powers

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism j : Y′ → Y, `pullbackCotensorator` is the comparison j^*(A ⊗ B) → j^*A ⊗ j^*B, transported from the sheaf tensor comparison. Naturality for the tensor of two morphisms is `pullbackCotensorator_tensorHom`, with specializations to whiskering on either side.

For invertible L, `pullbackPowIso_succ` identifies the comparison in degree k+1 with the cotensorator on L^k and L followed by the degree-k comparison tensored with the identity of j^*L. It follows from the recursive construction of `pullbackPowIso` and the identification of the first tensor power with L. `pullbackNatTensorPowIso_inv_succ` expresses that same arrow as the inverse of the oppositely oriented isomorphism `pullbackNatTensorPowIso`. The recursion concerns nonnegative powers. The multiplicativity of the pullback of sections, which the module docstring announces as the consequence of these steps, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartPullbackCotensorator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.mulMap_comp_pullbackNatTensorPowIso_inv`, `Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
