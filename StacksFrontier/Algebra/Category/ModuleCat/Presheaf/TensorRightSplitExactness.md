# Right tensoring preserves colimits of presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.TensorRightSplitExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings in universe `w` and `F` a presheaf of `O`-modules with section universe `max t w`. The instance `Stacks.preservesColimitsOfSize_tensorRight_split` says that the functor `M ↦ M ⊗ F` on presheaves of modules preserves colimits of size `max t w` (both index-object and index-arrow universes). Evaluations preserve and jointly reflect colimits; on sections the functor is `ModuleCat.tensorRightSplit`, which is a left adjoint.

There is no flatness hypothesis. The module docstring also announces left exactness of tensoring with an objectwise flat `F` and, for Tag 03EW, an epimorphism onto every presheaf of modules from one whose tensor functor is exact; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/TensorRightSplitExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.epi_fromFreeCoverSplit`, `Stacks.flat_freeCoverSplit_obj`, `Stacks.freeCoverSplit`, `Stacks.fromFreeCoverSplit`, `Stacks.fromFreeCoverSplit_app_freeSplitObjMk`, `Stacks.preservesFiniteColimits_tensorRight_split`, `Stacks.preservesFiniteLimits_tensorRight_freeCoverSplit`, `Stacks.preservesFiniteLimits_tensorRight_of_flat_obj_split`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
