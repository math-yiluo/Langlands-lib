# Reducing a nested projective twist comparison on sections

Module `StacksFrontier.AlgebraicGeometry.NestedCocycleReduction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For nested affine opens W ⊆ U in the base of a graded algebra, the twist on the relative projective chart over U has a comparison to the twist on the chart over W after pushforward. This file computes the unit factor and reduces the computation of the comparison to that of a remaining isomorphism.

The general lemmas evaluate pushforward of a sheaf map on a preimage, the unit of restriction to an open immersion as an ordinary section restriction, and the restriction maps in a restricted sheaf. Composable inclusions of opens yield one restriction map; their maps on sections do not depend on the proof of inclusion.

For an open V in the relative projective scheme, `chart_preimage_eq` identifies its inverse image in the smaller chart with the iterated preimage through the transition map. `image_preimage_le_preimage` gives the corresponding image inclusion without requiring V to lie over W. The comparison is the unit factor followed by the tail (`pushNested_eq`); `pushNestedUnit_app_val` computes its first factor. `pushNested_app_val_of` concludes that the whole action is restriction followed by the chart twist isomorphism, **assuming** the specified formula for the tail factor on sections. It does not establish a cocycle identity. The module docstring also lists the generic tail computation, the tail at the instance and three further structural lemmas on sections; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NestedCocycleReduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 12 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.NestedCocycleReduction.pushforwardComp_app_hom_val_app`, `Stacks.AlgebraicGeometry.NestedCocycleReduction.pushforwardCongr_app_hom_val_app`, `Stacks.AlgebraicGeometry.NestedCocycleReduction.pushforward_mapIso_hom_val_app`, `Stacks.AlgebraicGeometry.NestedCocycleReduction.tailGeneric_val_app`, `Stacks.AlgebraicGeometry.NestedCocycleReduction.tailOf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
