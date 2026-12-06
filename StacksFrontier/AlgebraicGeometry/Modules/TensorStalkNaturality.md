# Naturality of the tensor–stalk comparison

Module `StacksFrontier.AlgebraicGeometry.Modules.TensorStalkNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : A ⟶ B be a morphism of 𝒪_X-modules, G another module, and x ∈ X. `tensorRightMap` is f ⊗ 1_G : A ⊗ G ⟶ B ⊗ G. `stalkLinearMap_tensorRightMap_tensorSheafGerm` computes its stalk map on a germ represented by a pure tensor of sections: apply f to the first section and keep the second. Naturality of the map from section tensors to the sheaf tensor product gives that formula.

`tensorStalkEquiv_tensorRightMap` uses the tensor–stalk equivalences to identify the stalk map with f_x ⊗ 1_{G_x} (`LinearMap.rTensor`). The pure-tensor calculation extends to the full tensor product by linearity and representation of stalk elements by local sections. `injective_stalkLinearMap_tensorRightMap` deduces injectivity when f_x is bijective, by tensoring the corresponding linear equivalence. Mere injectivity of f_x is not the hypothesis. The module docstring also announces that surjectivity and vanishing of a stalk map survive tensoring; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TensorStalkNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.stalkLinearMap_tensorRightMap_eq_zero`, `AlgebraicGeometry.surjective_stalkLinearMap_tensorRightMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
