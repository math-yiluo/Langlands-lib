# Étale comparison of dimensions of closed subsets and fibre supports

Module `StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleFibreSupportDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an étale morphism, `topologicalKrullDimAt_preimage_eq_of_etale` compares the local dimensions of the inverse image of a closed subset and the subset at the corresponding points. Give the closed subset its closed subscheme structure and base-change the étale morphism along that immersion. The source and target of this base change are homeomorphic to the two subspaces, so the local-dimension theorem for étale maps applies. If the target subset attains its global dimension at the image point, `topologicalKrullDim_preimage_eq_of_etale` gives equality of the global dimensions and attainment at the point upstairs; the upper inequality uses the supremum of local dimensions.

For `u : X ⟶ Y` étale over `g : Y ⟶ S`, the fibre-comparison map `Scheme.Hom.fiberMapComp` is a base change of `u` (`isPullback_fiberMapComp`) and hence étale (the instance `etale_fiberMapComp`). `topologicalKrullDim_fiber_comp_eq_of_etale` gives equal dimensions of the two fibres if `g` is locally of finite type and both `g` and the composite have geometrically irreducible fibres. Those hypotheses allow the global dimensions to be read at a point and its image.

For finite-type modules on `X` and `Y` with the support upstairs equal to the inverse image of the support downstairs, `exists_mem_supp_fiber_dimension_of_etale` compares the supports of their restrictions to the fibres. If the point of the fibre of `g` given by `u x` lies in the support downstairs and that support attains its dimension there, then the point of the fibre of `u ≫ g` given by `x` lies in the support upstairs, which has the same dimension and attains it at that point. This uses the support-pullback formula to reduce to a closed subset of the fibre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleFibreSupportDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
