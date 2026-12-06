# Finite biproduct coordinates on stalks

Module `StacksFrontier.AlgebraicGeometry.ProjEulerSequence.BiproductStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `O` on a topological space X, a point x ∈ X, and a family `F` of sheaves of `O`-modules indexed by a finite type J that has a biproduct `⨁ F`, `stalkBiproductLift` sends a family (cⱼ) of stalk elements to ∑ⱼ (ιⱼ)ₓ(cⱼ) in the stalk of `⨁ F`. `stalkBiproductLift_stalkMap_π` recovers a stalk element from its projections by applying the additive stalk functor to the biproduct totality identity. `stalkMap_π_stalkMap_ι_self` and `stalkMap_π_stalkMap_ι_ne` apply functoriality to the diagonal and off-diagonal projection–inclusion identities, giving respectively the original element and zero. These last two lemmas require a biproduct but not the finite-type assumption.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjEulerSequence/BiproductStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
