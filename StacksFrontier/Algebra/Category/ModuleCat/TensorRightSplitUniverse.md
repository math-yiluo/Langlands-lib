# The tensor–Hom adjunction with independent universes

Module `StacksFrontier.Algebra.Category.ModuleCat.TensorRightSplitUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R : Type w` and a module `M : ModuleCat.{m} R`, `ModuleCat.tensorRightSplit M` sends `N` to `N ⊗_R M` and sends `f` to `f ⊗ id` (`tensorRightSplit_map_tmul`). Its right adjoint `ihomSplit M` sends `P` to the module of linear maps `M →ₗ[R] P`, with morphisms acting by postcomposition. The universes `w` and `m` are independent.

The adjunction `tensorHomAdjunctionSplit` uses the tensor currying and lifting maps. Their inverseness and naturality are checked on pure tensors and by linear-map extensionality. The instance `isLeftAdjoint_tensorRightSplit` records left adjointness. The module docstring also lists preservation of colimits, and of finite limits and exactness when `M` is flat; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/TensorRightSplitUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 5 are kept. The 5 left out are not needed by the results for which the extract is made: `ModuleCat.additive_tensorRightSplit`, `ModuleCat.exact_map_tensorRightSplit`, `ModuleCat.preservesColimitsOfSize_tensorRightSplit`, `ModuleCat.preservesFiniteColimits_tensorRightSplit`, `ModuleCat.preservesFiniteLimits_tensorRightSplit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
