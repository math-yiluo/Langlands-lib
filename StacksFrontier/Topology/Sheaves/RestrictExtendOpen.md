# The sheaf of sections over the intersection with an open

Module `StacksFrontier.Topology.Sheaves.RestrictExtendOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, U an open subset with inclusion j, and A any category. Write `openIntersection U` for the continuous functor W ↦ j(j⁻¹W) = W ∩ U on the opens of X, from `Stacks.Cohomology.RestrictionCover`. `openIntersection_obj_le` and `openIntersection_obj_le_right` state that j(j⁻¹W) lies in W and in U.

`TopologicalSpace.Opens.restrictExtend U A` is the functor on A-valued sheaves on X obtained by pushforward along `openIntersection U`, so its value on a sheaf ℱ has sections ℱ(W ∩ U) over W; the docstring describes it as j_* j⁻¹ ℱ, which the file does not prove. `toRestrictExtend U A` is the natural transformation ℱ ⟶ `restrictExtend U A` ℱ given by the restriction maps ℱ(W) ⟶ ℱ(W ∩ U). The simp lemmas `toRestrictExtend_app_hom_app` and `restrictExtend_map_hom_app` give the components over W, by definition.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RestrictExtendOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
