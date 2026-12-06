# The short exact cohomology sequence of a Milnor triangle

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorTriangleShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category with countable products, exact countable products and limits of shape ℕᵒᵖ. `DerivedCategory.exists_milnor_shortExact_of_distTriang`: given an inverse sequence F : ℕᵒᵖ ⥤ D(A) and a distinguished triangle K → ∏ Fₙ → ∏ Fₙ → K⟦1⟧ whose middle map is the difference map, supplied with its maps, the long exact cohomology sequence gives a short exact sequence in degree r. The left term is the cokernel of the product difference on the degree r−1 tower and the right term is the inverse limit of the degree r tower. The cohomology of the product is identified with the product of the cohomologies by `piComparison`, an isomorphism in this setting. The theorem identifies the left map via the connecting morphism and the right map via its tower projections. No splitting is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorTriangleShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
