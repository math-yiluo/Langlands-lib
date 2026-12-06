# Chart projections and criteria for immersions

Module `StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.ChartProjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the i-th standard chart D₊(Tᵢ) of ℙᴺ_S, `chartProjOf` sends a tuple of `m + 1` functions generating the unit ideal to the corresponding morphism to ℙᵐ_S over S. Let q : X ⟶ ℙᴺ_S and j : X ⟶ ℙᵐ_S be morphisms over the same f : X ⟶ S, and let P and s be families of global sections of invertible modules. `resLE_comp_chartProjOf` compares the chart restriction of q followed by `chartProjOf` with j on the nonvanishing open X_{Pᵢ}, required to lie both over the i-th target chart of q and in X_{s_α}. Assume the chart description of j there via the ratios of s, and that the functions defining the projection pull back to those restricted ratios. Naturality of the projective map of a tuple gives equality of the composite and j on this open.

`isImmersion_ι_comp_of_chart` then deduces immersivity of the restriction of q from that of j, cancelling the postcomposition and including the standard chart. More generally `isImmersion_of_comp_forall` uses target locality: near the image of each point, it suffices that the composite with some morphism out of the target be an immersion on the whole inverse image of that target open.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VanishingSystemImmersion/ChartProjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
