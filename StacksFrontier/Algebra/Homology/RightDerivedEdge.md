# The first edge map for a composite of additive functors

Module `StacksFrontier.Algebra.Homology.RightDerivedEdge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `P : A ⥤ B` and `Q : B ⥤ D` be additive functors between abelian categories, with injective resolutions in `A` and `B`, and let `P` preserve injective objects. `resolutionComparison` maps the chosen injective resolution of `P X` to `P` applied to the chosen injective resolution of `X`, extending `P` applied to the augmentation; it exists because the target is a complex of injective objects (`injective_mapHomologicalComplex_obj`). `edge` applies `Q` to this comparison and takes degree-`n` cohomology, giving a natural transformation `P ⋙ Q.rightDerived n ⟶ (P ⋙ Q).rightDerived n`, with components `RⁿQ(P X) ⟶ Rⁿ(P ⋙ Q)(X)`. No exactness hypothesis on `P` is needed.

`edge_app_eq` computes the same component with any injective resolutions `I` of `X` and `J` of `P X` and any map `J ⟶ P I` compatible with the augmentations. The key step is `homologyMap_map_eq_of_aug`: two maps from an injective resolution into a complex of injective objects that agree on the augmentation induce the same cohomology map after the additive `Q`. Naturality of `edge` is proved the same way. `isoRightDerivedObjComp` and its naturality restate Mathlib's identification of `Rⁿ(P ⋙ Q)(X)` with the cohomology of a resolution in the form that the rewriting needs.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/RightDerivedEdge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RightDerivedEdge.rightDerived_map_comp_edge_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
