# Properties of reindexed scheme diagrams

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.ShrinkInstances`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a functor E : J ⥤ K between index categories and a diagram D : K ⥤ Scheme, the instance `isAffineHom_comp_map` transfers affineness of the transitions of D to E ⋙ D. The instances `locallyOfFiniteType_terminal_from_comp_obj` and `quasiCompact_terminal_from_comp_obj` transfer local finite type and quasi-compactness of the maps from the stages to the terminal scheme, assumed for every stage of D, to the stages of E ⋙ D. In each case the map after reindexing is the original map at the image of the object or arrow. No cofinality condition is needed, and the two index categories may lie in any universes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/ShrinkInstances.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
